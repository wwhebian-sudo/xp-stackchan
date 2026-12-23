/*
 * M5 键盘端固件 —— Cardputer ADV（BLE 外设）
 *  - BLE server 广播 XP-KBD，NOTIFY 特征发送 8B 帧（替代 ESP-NOW）
 *  - 逐键差分：DOWN / UP 都上报；帧内附坐标 coord 与库原始码 raw
 *  - 心跳回传 board_id / 当前按下键数；断线自动重广播
 *  - 与主机 WiFi 共存：键盘只走 BLE，不占 WiFi 信道
 *
 * 协议帧（与 host/main.cpp 一致）：
 *   magic | type | mods | key | state | seq(2) | coord | raw
 */

#include <Arduino.h>
#include <M5Cardputer.h>
#include "font_mini.h"
#include <BLEDevice.h>
#include <BLEServer.h>
#include <BLEUtils.h>
#include <BLE2902.h>
#include <vector>
#include <algorithm>

// Nordic UART Service（notify 方向 kbd->host）
#define SVC_UUID    "6e400001-b5a3-f393-e0a9-e50e24dcca9e"
#define CHR_TX_UUID "6e400003-b5a3-f393-e0a9-e50e24dcca9e"
#define CHR_RX_UUID "6e400002-b5a3-f393-e0a9-e50e24dcca9e"   // host -> kbd：状态帧

// ---------- 协议定义（与 host/main.cpp 保持一致） ----------
#define FRAME_MAGIC 0xAE

enum FrameType : uint8_t {
    FRAME_KEY       = 0x01,
    FRAME_STATUS    = 0x02,
    FRAME_HEARTBEAT = 0x03
};

#define MOD_SHIFT 0x01
#define MOD_CTRL  0x02
#define MOD_ALT   0x04
#define MOD_FN    0x08

// 协议内部编码（前缀 XP_ 避免与库内 KEY_* 宏冲突）
#define XP_ENTER      0x0A
#define XP_BKSP       0x08
#define XP_ESC        0x1B
#define XP_TAB        0x09
#define XP_UP         0x80
#define XP_DOWN       0x81
#define XP_LEFT       0x82
#define XP_RIGHT      0x83

// 库内键码（Keyboard_def.h，标定用原样透传）
#define LIB_FN    0xFF
#define LIB_OPT   0x00
#define LIB_CTRL  0x80
#define LIB_SHIFT 0x81
#define LIB_ALT   0x82
#define LIB_BKSP  0x2A
#define LIB_TAB   0x2B
#define LIB_ENTER 0x28

typedef struct __attribute__((packed)) {
    uint8_t  magic;
    uint8_t  type;
    uint8_t  mods;
    uint8_t  key;
    uint8_t  state;
    uint16_t seq;
    uint8_t  coord;
    uint8_t  raw;
} frame_t;

static uint16_t g_seq      = 0;
static uint32_t g_txCount  = 0;
static uint32_t g_lastHbMs = 0;
static uint32_t g_lastDrawMs = 0;
static String   g_lastKey  = "-";

static BLECharacteristic *g_pTx = nullptr;
static volatile bool      g_bleConnected = false;

// 上一轮按下的坐标集合，用于逐键差分
static std::vector<Point2D_t> g_prev;

class SrvCB : public BLEServerCallbacks {
    void onConnect(BLEServer *s) override    { g_bleConnected = true; }
    void onDisconnect(BLEServer *s) override { g_bleConnected = false; BLEDevice::startAdvertising(); }
};

static uint8_t readMods(const Keyboard_Class::KeysState &s) {
    uint8_t m = 0;
    if (s.shift) m |= MOD_SHIFT;
    if (s.ctrl)  m |= MOD_CTRL;
    if (s.opt || s.alt) m |= MOD_ALT;
    if (s.fn)    m |= MOD_FN;
    return m;
}

static bool containsPos(const std::vector<Point2D_t> &v, const Point2D_t &p) {
    return std::find(v.begin(), v.end(), p) != v.end();
}

// 库键码 -> 协议码；返回 true 表示特殊/修饰键，false 表示可打印字符透传
static bool mapSpecial(uint8_t lib, uint8_t &out) {
    switch (lib) {
        case LIB_ENTER: out = XP_ENTER; return true;
        case LIB_BKSP:  out = XP_BKSP;  return true;
        case LIB_TAB:   out = XP_TAB;   return true;
        case LIB_CTRL:  out = LIB_CTRL; return true;
        case LIB_SHIFT: out = LIB_SHIFT; return true;
        case LIB_ALT:   out = LIB_ALT;  return true;
        case LIB_FN:    out = LIB_FN;    return true;
        case LIB_OPT:   out = LIB_OPT;  return true;
        default: return false;
    }
}

static void sendFrame(uint8_t type, uint8_t mods, uint8_t key, uint8_t state,
                      uint8_t coord, uint8_t raw) {
    frame_t f;
    f.magic = FRAME_MAGIC;
    f.type  = type;
    f.mods  = mods;
    f.key   = key;
    f.state = state;
    f.seq   = g_seq++;
    f.coord = coord;
    f.raw   = raw;
    if (g_bleConnected && g_pTx) {
        g_pTx->setValue((uint8_t *)&f, sizeof(f));
        g_pTx->notify();
        g_txCount++;
    }
}

// ================= 副屏：两台设备的状态仪表盘 =================
// 主机(Chan) 每 800ms 写一帧 12B 状态过来，这里只负责显示。
struct hstat_t {
    uint8_t magic, type, bat, chg, flags, hour, min;
    uint8_t ip[4];
    uint8_t app;
} __attribute__((packed));

static hstat_t  g_stat;
static bool     g_haveStat = false;
static uint32_t g_statMs   = 0;
static uint32_t g_bootMs   = 0;

class RxCB : public BLECharacteristicCallbacks {
    void onWrite(BLECharacteristic *ch) override {
        std::string v = ch->getValue();
        if (v.size() >= sizeof(hstat_t) && (uint8_t)v[0] == 0x5A) {
            memcpy(&g_stat, v.data(), sizeof(hstat_t));
            g_haveStat = true;
            g_statMs   = millis();
        }
    }
};

// 配色
#define C_HDR   0x1B4C8F
#define C_PANEL 0x141C24
#define C_EDGE  0x3C5A78
#define C_GREEN 0x35D07A
#define C_RED   0xE05A4B
#define C_GRAY  0x8A97A3
#define C_YEL   0xE8C24A

static const char *APP_NAME[11] = {"Desk", "Note", "About", "File", "Net", "Music", "Trash", "QQ", "Calc", "Mine", "Cmd"};

// 更新一块文字（先填底色再写字，避免残影）
static void putStr(int x, int y, int w, int h, uint16_t bg, uint16_t fg,
                   const char *s, int size = 1) {
    auto &d = M5Cardputer.Display;
    d.fillRect(x, y, w, h, bg);
    d.setTextSize(size);
    d.setTextColor(fg, bg);
    d.setCursor(x + 1, y + (h - 8 * size) / 2);
    d.print(s);
}

// ---------- 极小中文字库（只有 font_mini.h 里那几个字） ----------
static int miniIdx(unsigned cp) {
    for (int i = 0; i < (int)(sizeof(MINI_CP) / sizeof(MINI_CP[0])); i++)
        if (MINI_CP[i] == cp) return i;
    return -1;
}
static void putCN(const char *s, int x, int y, uint16_t fg, uint16_t bg) {
    auto &d = M5Cardputer.Display;
    int k = 0;
    while (s[k]) {
        unsigned char c = (unsigned char)s[k];
        unsigned cp; int n;
        if (c >= 0xF0)      { cp = c & 0x07; n = 4; }
        else if (c >= 0xE0) { cp = c & 0x0F; n = 3; }
        else if (c >= 0xC0) { cp = c & 0x1F; n = 2; }
        else                { cp = c;        n = 1; }
        for (int i = 1; i < n; i++) cp = (cp << 6) | ((unsigned char)s[k + i] & 0x3F);
        int idx = miniIdx(cp);
        if (idx >= 0) {
            for (int r = 0; r < 16; r++) {
                uint16_t bits = ((uint16_t)MINI_16[idx][r * 2] << 8) | MINI_16[idx][r * 2 + 1];
                for (int cx = 0; cx < 16; cx++)
                    d.drawPixel(x + cx, y + r, (bits & (0x8000 >> cx)) ? fg : bg);
            }
        }
        x += 16;
        k += n;
    }
}

static void putBatBar(int x, int y, int w, int h, int pct, uint16_t fg) {
    auto &d = M5Cardputer.Display;
    d.fillRect(x, y, w, h, C_PANEL);
    d.drawRect(x, y, w, h, C_EDGE);
    int inw = (w - 4) * pct / 100;
    if (inw > 0) d.fillRect(x + 2, y + 2, inw, h - 4, fg);
}

static int g_rot = 1;   // 实际使用的旋转，显示在副屏角上方便核对

struct view_t {
    int16_t hb = -1, kb = -1;
    uint8_t hchg = 9, kchg = 9, hh = 99, mm = 99;
    uint8_t wif = 9, lnk = 9, app = 99, iplast = 255, alive = 9;
    uint32_t tx = 0xFFFFFFFF, up = 0xFFFFFFFF;
} g_view;

static void drawFrame() {
    auto &d = M5Cardputer.Display;
    d.fillScreen(BLACK);
    d.fillRect(0, 0, 240, 14, C_HDR);
    d.setTextSize(1);
    d.setTextColor(WHITE, C_HDR);
    d.setCursor(5, 3);
    d.print("XP-KBD");
    {
        char t[16];
        snprintf(t, sizeof t, "%dx%d r%d", (int)d.width(), (int)d.height(), g_rot);
        int tw = (int)strlen(t) * 6;
        d.setCursor(238 - tw, 3);
        d.print(t);
    }

    // 两块面板
    d.fillRect(3, 16, 114, 64, C_PANEL);
    d.drawRect(3, 16, 114, 64, C_EDGE);
    d.fillRect(123, 16, 114, 64, C_PANEL);
    d.drawRect(123, 16, 114, 64, C_EDGE);
    d.setTextColor(C_GRAY, C_PANEL);
    d.setCursor(8, 20);  d.print("CHAN  80:45");
    d.setCursor(128, 20); d.print("ADV   kbd");
}

static void drawScreen() {
    if (!g_haveStat || millis() - g_statMs > 4000) {
        // 还没收到主机状态：先画等链路
        if (g_view.alive != 0) {
            g_view.alive = 0;
            drawFrame();
            putStr(5, 40, 230, 16, BLACK, C_GRAY, "waiting for host...", 1);
        }
        return;
    }
    if (g_view.alive != 1) { g_view.alive = 1; drawFrame(); }

    auto &d = M5Cardputer.Display;
    int hb = (int)g_stat.bat, kb = (int)M5Cardputer.Power.getBatteryLevel();
    uint8_t hchg = g_stat.chg & 1, kchg = M5Cardputer.Power.isCharging() ? 1 : 0;
    uint8_t wif = g_stat.flags & 1, lnk = 1, app = g_stat.app;

    // 顶部时间
    if (g_stat.hour != g_view.hh || g_stat.min != g_view.mm) {
        g_view.hh = g_stat.hour; g_view.mm = g_stat.min;
        char t[8]; snprintf(t, sizeof t, "%02u:%02u", g_stat.hour, g_stat.min);
        putStr(190, 1, 46, 12, C_HDR, WHITE, t);
    }

    // 主机电量
    if (hb != g_view.hb || hchg != g_view.hchg) {
        g_view.hb = hb; g_view.hchg = hchg;
        putBatBar(8, 32, 104, 12, hb, hchg ? C_YEL : (hb < 20 ? C_RED : C_GREEN));
        char t[8]; snprintf(t, sizeof t, "%d%%", hb);
        putStr(8, 46, 50, 18, C_PANEL, WHITE, t, 2);
        putStr(66, 52, 44, 10, C_PANEL, C_YEL, hchg ? "CHG" : "");
    }
    // 键盘电量
    if (kb != g_view.kb || kchg != g_view.kchg) {
        g_view.kb = kb; g_view.kchg = kchg;
        putBatBar(128, 32, 104, 12, kb, kchg ? C_YEL : (kb < 20 ? C_RED : C_GREEN));
        char t[8]; snprintf(t, sizeof t, "%d%%", kb);
        putStr(128, 46, 50, 18, C_PANEL, WHITE, t, 2);
        putStr(186, 52, 44, 10, C_PANEL, C_YEL, kchg ? "CHG" : "");
    }
    // 主机联网 / 链路
    if (wif != g_view.wif || lnk != g_view.lnk) {
        g_view.wif = wif; g_view.lnk = lnk;
        putStr(8, 66, 104, 10, C_PANEL, wif ? C_GREEN : C_RED, wif ? "WiFi online" : "WiFi down");
        putStr(128, 66, 104, 10, C_PANEL, C_GREEN, "BLE linked");
    }
    // 页脚：IP / 应用 / 计数
    if (g_stat.ip[3] != g_view.iplast || app != g_view.app) {
        g_view.iplast = g_stat.ip[3]; g_view.app = app;
        char t[40];
        snprintf(t, sizeof t, "%u.%u.%u.%u", g_stat.ip[0], g_stat.ip[1], g_stat.ip[2], g_stat.ip[3]);
        putCN("网页", 6, 82, C_YEL, BLACK);
        putStr(44, 82, 190, 16, BLACK, WHITE, t, 2);
        snprintf(t, sizeof t, "App %-5s  Key %s", app < 11 ? APP_NAME[app] : "?", g_lastKey.c_str());
        putStr(4, 100, 232, 10, BLACK, WHITE, t);
    }
    // 每次都要更新的两行（按秒变化才重画，避免 250ms 抖一次）
    uint32_t up = (millis() - g_bootMs) / 1000;
    if (up != g_view.up || g_txCount != g_view.tx) {
        g_view.up = up; g_view.tx = g_txCount;
        char t2[48];
        snprintf(t2, sizeof t2, "TX %lu   up %02lu:%02lu:%02lu   age %lus",
                 (unsigned long)g_txCount, (unsigned long)(up / 3600), (unsigned long)(up / 60 % 60),
                 (unsigned long)(up % 60), (unsigned long)((millis() - g_statMs) / 1000));
        putStr(4, 112, 232, 10, BLACK, C_GRAY, t2);
        snprintf(t2, sizeof t2, "last key %s", g_lastKey.c_str());
        putStr(4, 122, 232, 10, BLACK, C_GRAY, t2);
    }
}

void setup() {
    Serial.begin(115200);
    delay(100);

    auto cfg = M5.config();
    M5Cardputer.begin(cfg, true);   // true = 启用键盘
    g_bootMs = millis();
    // 自动挑横屏：先把四种旋转的尺寸打出来，再选 width>height 的那个
    for (int r = 0; r < 4; r++) {
        M5Cardputer.Display.setRotation(r);
        Serial.printf("[kbd] rot %d -> %dx%d\n", r,
                      (int)M5Cardputer.Display.width(), (int)M5Cardputer.Display.height());
    }
    int rot = 1;
    const int tryRot[4] = {3, 1, 0, 2};   // 优先翻转 90°（原来的 1 是转反的）
    for (int i = 0; i < 4; i++) {
        M5Cardputer.Display.setRotation(tryRot[i]);
        if (M5Cardputer.Display.width() > M5Cardputer.Display.height()) { rot = tryRot[i]; break; }
    }
    g_rot = rot;
    M5Cardputer.Display.setRotation(rot);
    Serial.printf("[kbd] use rot %d -> %dx%d\n", rot,
                  (int)M5Cardputer.Display.width(), (int)M5Cardputer.Display.height());
    M5Cardputer.Display.fillScreen(BLACK);

    BLEDevice::init("XP-KBD");
    BLEServer *pServer = BLEDevice::createServer();
    pServer->setCallbacks(new SrvCB());
    BLEService *pService = pServer->createService(SVC_UUID);
    g_pTx = pService->createCharacteristic(
                CHR_TX_UUID, BLECharacteristic::PROPERTY_NOTIFY);
    g_pTx->addDescriptor(new BLE2902());   // CCCD，供主机订阅
    // 反方向：主机写状态帧过来（电量/时间/联网），副屏显示
    BLECharacteristic *pRx = pService->createCharacteristic(
                CHR_RX_UUID, BLECharacteristic::PROPERTY_WRITE | BLECharacteristic::PROPERTY_WRITE_NR);
    pRx->setCallbacks(new RxCB());
    pService->start();

    BLEAdvertising *pAdv = BLEDevice::getAdvertising();
    pAdv->addServiceUUID(SVC_UUID);
    pAdv->setScanResponse(true);
    pAdv->setMinPreferred(0x06);
    BLEDevice::startAdvertising();

    Serial.printf("[kbd] BLE XP-KBD addr: %s\n", BLEDevice::getAddress().toString().c_str());
    Serial.printf("[kbd] board id: %d\n", (int)M5.getBoard());
}

void loop() {
    M5Cardputer.update();

    const auto &cur = M5Cardputer.Keyboard.keyList();
    Keyboard_Class::KeysState st = M5Cardputer.Keyboard.keysState();
    uint8_t mods = readMods(st);

    // DOWN：当前有、上一轮无
    for (const auto &p : cur) {
        if (containsPos(g_prev, p)) continue;

        KeyValue_t kv  = M5Cardputer.Keyboard.getKeyValue(p);
        uint8_t first  = (uint8_t)kv.value_first;
        uint8_t coord  = ((p.y & 0x0F) << 4) | (p.x & 0x0F);
        uint8_t special;

        if (mapSpecial(first, special)) {
            sendFrame(FRAME_KEY, mods, special, 1, coord, first);
            g_lastKey = "0x" + String(first, HEX);
        } else {
            uint8_t ch = (uint8_t)M5Cardputer.Keyboard.getKey(p);
            sendFrame(FRAME_KEY, mods, ch, 1, coord, first);
            g_lastKey = String((char)ch);
        }
        Serial.printf("[key DOWN] raw=0x%02X coord=%d,%d mods=0x%02X ch=0x%02X\n",
                      first, p.y, p.x, mods,
                      mapSpecial(first, special) ? special :
                      (uint8_t)M5Cardputer.Keyboard.getKey(p));
    }

    // UP：上一轮有、当前无
    for (const auto &p : g_prev) {
        if (containsPos(cur, p)) continue;

        KeyValue_t kv = M5Cardputer.Keyboard.getKeyValue(p);
        uint8_t first = (uint8_t)kv.value_first;
        uint8_t coord = ((p.y & 0x0F) << 4) | (p.x & 0x0F);
        sendFrame(FRAME_KEY, mods, first, 0, coord, first);
        Serial.printf("[key UP]   raw=0x%02X coord=%d,%d\n", first, p.y, p.x);
    }

    g_prev = cur;

    if (millis() - g_lastHbMs > 1000) {
        uint8_t keys    = M5Cardputer.Keyboard.isPressed();
        uint8_t boardId = (uint8_t)((int)M5.getBoard() & 0xFF);
        sendFrame(FRAME_HEARTBEAT, boardId, keys, 1, 0xFF, 0);
        g_lastHbMs = millis();
    }

    // 副屏 250ms 一跳；内容没变的地方不重画，所以不会闪
    if (millis() - g_lastDrawMs > 250) {
        g_lastDrawMs = millis();
        drawScreen();
    }

    // 每 5s 报一次收到的状态帧，便于串口核对（不带屏幕也能验通路）
    static uint32_t s_lastStatLog = 0;
    if (millis() - s_lastStatLog > 5000) {
        s_lastStatLog = millis();
        Serial.printf("[stat] have=%d bat=%u chg=%u %02u:%02u wifi=%u app=%u ip=%u.%u.%u.%u | self bat=%d chg=%d\n",
                      (int)g_haveStat, g_stat.bat, g_stat.chg, g_stat.hour, g_stat.min,
                      g_stat.flags & 1, g_stat.app,
                      g_stat.ip[0], g_stat.ip[1], g_stat.ip[2], g_stat.ip[3],
                      (int)M5Cardputer.Power.getBatteryLevel(),
                      (int)M5Cardputer.Power.isCharging());
    }
    delay(10);
}
