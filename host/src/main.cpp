/*
 * M4 主机固件 —— StackChan (CoreS3) 本机 XP 可交互桌面
 *  - ESP-NOW 接收键盘帧（协议同 kbd/main.cpp），16 槽环形队列防连续帧覆盖
 *  - M5GFX 直绘：壁纸 / 图标(可选中高亮) / 任务栏(Start + 编译时刻基准时钟) / 记事本 / About
 *  - 交互：
 *      Fn+三角标点   桌面焦点上下；记事本内光标上下左右移动
 *      Enter(桌面)   打开焦点图标；Enter(记事本) 换行
 *      Ctrl+W        关闭当前应用回桌面
 *      Ctrl+N        清空记事本（仅记事本前台）
 *      可打印/Bksp/Tab 仅在记事本前台入库（光标感知插入/删除）
 *  - 内置应用：Notepad(记事本)、About(系统信息, Computer 图标)
 *  - 脏标记局部刷新：仅状态变化或时钟跳秒时重绘，不再每 20ms 全屏刷
 * 说明：未接 LVGL；中文需外置字库，标签英文占位，中文字形留后续。
 */

#include <Arduino.h>
#include <M5Unified.h>
#include <WiFi.h>
#include <HTTPClient.h>
#include <WiFiClientSecure.h>
#include <WebServer.h>
#include <ESPmDNS.h>
#include "esp_camera.h"
#include <BLEDevice.h>
#include <BLEClient.h>
#include <BLEUtils.h>
#include <BLEScan.h>
#include <BLEAdvertisedDevice.h>
#include <SD.h>
#include <FS.h>
#if __has_include(<SD_MMC.h>)
#include <SD_MMC.h>
#endif
#include <cstring>
#include "esp_heap_caps.h"
#include <time.h>
#include <atomic>
#include <cstdarg>
#include <cmath>
#include "font_cn.h"
#include "xp_snd.h"
#include <AudioOutput.h>
#include <AudioFileSourceFS.h>
#include <AudioFileSourcePROGMEM.h>
#include <AudioFileSourceID3.h>
#include <AudioGeneratorMP3.h>
#include <AudioGeneratorWAV.h>
#include "AudioOutputM5Speaker.h"

// ---------- 协议定义（与 kbd/main.cpp 保持一致） ----------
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

#define XP_ENTER      0x0A
#define XP_BKSP       0x08
#define XP_ESC        0x1B
#define XP_TAB        0x09
#define XP_UP         0x80
#define XP_DOWN       0x81
#define XP_LEFT       0x82
#define XP_RIGHT      0x83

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

// 键盘端 MAC（按实际填写，记录，暂不强制拒收）
static uint8_t kbdMac[] = {0x70, 0xAF, 0x09, 0xDE, 0xF2, 0x88};

// ---------- 接收环形队列（避免单缓冲被快速连续帧覆盖导致 DOWN 丢失） ----------
#define QUEUE_LEN 16
static frame_t          g_queue[QUEUE_LEN];
static volatile uint8_t g_qHead = 0;
static volatile uint8_t g_qTail = 0;
static portMUX_TYPE     g_qMux  = portMUX_INITIALIZER_UNLOCKED;
static uint32_t         g_lastRxMs = 0;
static uint32_t         g_rxCount   = 0;

// ---------- 桌面状态 ----------
enum AppId : uint8_t { APP_DESKTOP = 0, APP_NOTEPAD = 1, APP_ABOUT = 2, APP_FILES = 3, APP_NETWORK = 4, APP_MUSIC = 5, APP_TRASH = 6, APP_QQ = 7, APP_CALC = 8, APP_MINE = 9, APP_CMD = 10 };

static const char *ICON_LABEL[] = {"计算机", "文件", "记事本", "回收站", "网络", "音乐", "QQ"};
#define ICON_COUNT    7
#define ICON_COMPUTER 0
#define ICON_DOCS     1
#define ICON_NOTEPAD  2
#define ICON_TRASH    3
#define ICON_NETWORK  4
#define ICON_MUSIC    5
#define ICON_QQ       6
#define ICON_CALC     7   // 仅开始菜单用，不上桌面
#define ICON_MINE     8   // 仅开始菜单用，不上桌面
#define ICON_CMD      9   // 仅开始菜单用，不上桌面

// 文件管理器状态
#define MAX_FILES 40
static String   g_fileName[MAX_FILES];
static bool     g_fileDir[MAX_FILES];
static int      g_fileCount = 0;
static int      g_fileSel = 0;
static String   g_curDir = "/";

// 回收站状态（/trash 目录 + .manifest 记录原路径）
#define MAX_TRASH 40
#define TRASH_DIR "/trash"
#define TRASH_MANIFEST "/trash/.manifest"
static String   g_trashName[MAX_TRASH];   // trash 内文件名
static String   g_trashOrig[MAX_TRASH];   // 原始完整路径
static int      g_trashCount = 0;
static int      g_trashSel = 0;

// 网络连接（模拟拨号 + NTP 对时）
static const char *WIFI_SSID_DEFAULT = "";
static const char *WIFI_PASS_DEFAULT = "";
enum NetState : uint8_t { NET_IDLE = 0, NET_DIALING = 1, NET_ONLINE = 2, NET_FAIL = 3, NET_RECONN = 4 };
static uint8_t  g_netState = NET_IDLE;
static String   g_netUser = WIFI_SSID_DEFAULT;
static String   g_netPass = WIFI_PASS_DEFAULT;
// 多套配置：家里/学校各一套，自动挑在附近的那套（/net.conf 里 ssid/pass、ssid2/pass2、ssid3/pass3）
static String   g_profSsid[3];
static String   g_profPass[3];
static uint8_t  g_profN = 0;
static int      g_netField = 0;       // 0=用户名 1=密码
static String   g_netMsg;
static uint32_t g_netDialStart = 0;
static bool     g_netAuto = true;     // 开机自动拨号 + 掉线自动重连
static uint32_t g_netUpSince = 0;     // 本次在线起点（用于 6h 重对时）
static uint32_t g_netLostMs = 0;      // 掉线检测起点
static uint32_t g_netRetryMs = 0;     // 下次重试时刻
static uint8_t  g_netRetry = 0;       // 连续重试次数（退避用）
static uint32_t g_netScanMs = 0;      // 上次"失败后扫描"时刻（限流，别每轮都卡几秒）
static bool     g_netAutoPending = false;
static String   g_netSavedUser, g_netSavedPass;   // 与 SD 上已存的值比对，改动才回写
static const char *NET_CONF = "/net.conf";

// 附近 2.4G 网络候选（网络连接窗口里 ↑↓ 选、Enter 填入）
#define NET_AP_MAX 3
static String  g_apSsid[NET_AP_MAX];
static int32_t g_apRssi[NET_AP_MAX];
static uint8_t g_apCount = 0;
static uint8_t g_apSel   = 0;

// 音乐播放器状态
#define MAX_MP3 20
static String   g_mp3List[MAX_MP3];
static int      g_mp3Count = 0;
static int      g_mp3Index = 0;
static bool     g_mp3Playing = false;
static AudioFileSourceFS *g_mp3File = nullptr;
static AudioFileSourceID3 *g_mp3Id3 = nullptr;
static AudioGeneratorMP3    g_mp3Gen;
static AudioGeneratorWAV    g_wavGen;
static AudioGenerator      *g_gen = nullptr;
static AudioOutputM5Speaker *g_out = nullptr;
static std::atomic<int>     g_trackReq { 0 };
static TaskHandle_t         g_decodeTask = nullptr;
static SemaphoreHandle_t    g_audioMux = nullptr;   // 递归锁，保护跨核音频操作
static bool     g_paused = false;
static int      g_volume = 200;          // 0..255（界面值），实际给扬声器做平方映射
static uint32_t g_playStartMs = 0;       // 本曲开始播放时刻
static uint32_t g_pauseAccumMs = 0;      // 累计暂停时长
static uint32_t g_pauseStartMs = 0;      // 本次暂停起点
static uint32_t g_pauseDrainUntil = 0;   // 暂停后继续解码的时间点，把已排队音频放完不留爆音
static uint32_t g_lastMusicRefresh = 0;  // 播放器界面定时刷新

static String   g_text;                 // 记事本内容
static int      g_cursor = 0;           // 光标下标（插在该下标前），0..length
static int      g_noteScroll = 0;       // 记事本可视行滚动起点（光标跟随）
static int      g_targetCol = 0;        // 上下移动对齐用的目标列（字符列）

// 可视行折行布局：每个可视行记录字符下标起点与长度
struct WrapLine { int start; int len; };
#define MAX_WRAP 48
static WrapLine g_wrap[MAX_WRAP];
static int      g_wrapCount = 0;
static uint8_t  g_activeApp  = APP_DESKTOP;  // 开机落在桌面（XP 就是这样）
static int      g_focusIcon  = ICON_NOTEPAD;
static bool     g_dirty       = true;
static String   g_statusMsg;            // 底部占位提示
static uint32_t g_statusUntil = 0;
static uint32_t g_bootMs      = 0;
static uint32_t g_lastStatMs  = 0;
static uint32_t g_lastMineRefresh = 0;
static bool     g_minePartial = false;
static uint32_t g_baseClockSec = 0;   // 时钟基准（编译时刻，掉电重置）
static uint32_t g_lastAliveMs = 0;
static int      g_lastSec     = -1;
static uint32_t g_drawMs      = 0;   // 最近一次 drawDesktop 耗时(ms)，探针
// 局部刷新状态
static int      g_lastDrawnApp   = -1;
static int      g_lastDrawnFocus = -1;
static bool     g_forceFull      = true;   // 强制整屏（状态栏提示等跨区变化）
static bool     g_musicPartial   = false;  // 音乐仅刷动态区
static bool     g_keyThisFrame   = false;
// ---------- 多任务窗口管理 ----------
static uint16_t g_openMask = 0;   // bit(appId)=已打开；开机一个窗口都不开
static uint16_t g_minMask  = 0;   // bit(appId)=最小化
static inline uint16_t appBit(int id) { return (uint16_t)(1u << id); }
static void appActivate(int id) {
    g_openMask |= appBit(id);
    g_minMask &= ~appBit(id);
    g_activeApp = (uint8_t)id;
    g_forceFull = true; g_dirty = true;
}
static void appMinimize() {
    if (g_activeApp == APP_DESKTOP) return;
    g_minMask |= appBit(g_activeApp);
    g_activeApp = APP_DESKTOP;
    g_forceFull = true; g_dirty = true;
}
static void appCloseCurrent() {
    if (g_activeApp == APP_DESKTOP) return;
    g_openMask &= ~appBit(g_activeApp);
    g_minMask &= ~appBit(g_activeApp);
    g_activeApp = APP_DESKTOP;
    g_forceFull = true; g_dirty = true;
}
static void appCycle(int dir) {
    if (!g_openMask) return;
    int cur = g_activeApp;
    for (int step = 1; step <= 11; step++) {
        int id = ((cur + dir * step) % 11 + 11) % 11;
        if (id == APP_DESKTOP) continue;
        if (g_openMask & appBit(id)) { appActivate(id); return; }
    }
}
// ---------- 开始菜单 / 电源 ----------
static bool g_startOpen = false;
static int  g_startSel  = 0;    // 0..5 左栏程序, 6..8 右栏系统
static bool g_powerOff  = false;
// ---------- 屏幕保护 ----------
static bool     g_saverOn    = false;
static uint32_t g_lastActMs  = 0;        // 最近一次按键时刻
static uint32_t g_saverLastMs = 0;       // 屏保上次绘帧时刻
static const uint32_t SAVER_IDLE_MS = 60000;
#define START_LEFT_N  7
#define START_RIGHT_N 3
static const size_t TEXT_MAX  = 512;

static uint16_t rgb565(uint8_t r, uint8_t g, uint8_t b) {
    return (uint16_t)(((r & 0xF8) << 8) | ((g & 0xFC) << 3) | (b >> 3));
}

// 解析 __TIME__ "HH:MM:SS" 为当日秒数（无 RTC 电池，仅作上电走时基准）
static uint32_t compileClockSec() {
    const char *t = __TIME__;
    int hh = (t[0] - '0') * 10 + (t[1] - '0');
    int mm = (t[3] - '0') * 10 + (t[4] - '0');
    int ss = (t[6] - '0') * 10 + (t[7] - '0');
    return (uint32_t)(hh * 3600 + mm * 60 + ss);
}

// 非阻塞调试输出：USBCDC::write 在 TX 缓冲满且对端不读时会死循环阻塞主循环。
// 这里先格式化到栈缓冲，仅当 availableForWrite 足够时才写，否则整条丢弃，绝不阻塞。
static void dbg(const char *fmt, ...) {
    char buf[256];
    va_list ap;
    va_start(ap, fmt);
    int n = vsnprintf(buf, sizeof(buf), fmt, ap);
    va_end(ap);
    if (n <= 0) return;
    if (n >= (int)sizeof(buf)) n = sizeof(buf) - 1;
    if (Serial.availableForWrite() < n) return;   // 缓冲不足 -> 丢弃
    Serial.write((const uint8_t *)buf, (size_t)n);
}

// ---------- BLE 中心（client）链路 ----------
#define SVC_UUID    "6e400001-b5a3-f393-e0a9-e50e24dcca9e"
#define CHR_TX_UUID "6e400003-b5a3-f393-e0a9-e50e24dcca9e"
#define CHR_RX_UUID "6e400002-b5a3-f393-e0a9-e50e24dcca9e"   // host -> kbd：状态帧

static volatile bool          g_bleConnected = false;
static BLEAdvertisedDevice   *g_pFound  = nullptr;
static BLEClient             *g_pClient = nullptr;
static BLERemoteCharacteristic *g_kbdRx = nullptr;   // 给键盘副屏推状态用

// 状态帧（12B，无应答写）：键盘副屏据此显示两台设备的电量/时间/联网
static void bleStatusPush() {
    if (!g_bleConnected || !g_kbdRx) return;
    uint8_t p[12];
    uint32_t sec = (g_baseClockSec + (millis() - g_bootMs) / 1000) % 86400;
    bool online = (WiFi.status() == WL_CONNECTED);
    IPAddress ip = WiFi.localIP();
    p[0]  = 0x5A;
    p[1]  = 0x02;
    p[2]  = (uint8_t)constrain((int)M5.Power.getBatteryLevel(), 0, 100);
    p[3]  = (uint8_t)(M5.Power.isCharging() ? 1 : 0);
    p[4]  = (uint8_t)((online ? 1 : 0) | (g_bleConnected ? 2 : 0));
    p[5]  = (uint8_t)(sec / 3600 % 24);
    p[6]  = (uint8_t)(sec / 60 % 60);
    p[7]  = ip[0]; p[8] = ip[1]; p[9] = ip[2]; p[10] = ip[3];
    p[11] = g_activeApp;
    g_kbdRx->writeValue(p, sizeof(p), false);
}

static void enqueueFrame(const frame_t *f) {
    portENTER_CRITICAL(&g_qMux);
    uint8_t next = (uint8_t)((g_qTail + 1) % QUEUE_LEN);
    if (next != g_qHead) { g_queue[g_qTail] = *f; g_qTail = next; }
    portEXIT_CRITICAL(&g_qMux);
    g_lastRxMs = millis();
    g_rxCount++;
}

// 键盘 notify 回调：8B 帧入队，与原 ESP-NOW 接收同路
static void notifyCB(BLERemoteCharacteristic *c, uint8_t *data, size_t len, bool isNotify) {
    if (len < sizeof(frame_t)) return;
    const frame_t *f = reinterpret_cast<const frame_t *>(data);
    if (f->magic != FRAME_MAGIC) return;
    enqueueFrame(f);
}

class HostClientCB : public BLEClientCallbacks {
    void onConnect(BLEClient *c) override    { g_bleConnected = true;  dbg("[ble] connected\n"); }
    void onDisconnect(BLEClient *c) override { g_bleConnected = false; g_kbdRx = nullptr; dbg("[ble] disconnected\n"); }
};

class HostScanCB : public BLEAdvertisedDeviceCallbacks {
    void onResult(BLEAdvertisedDevice dev) override {
        bool match = (dev.getName() == String("XP-KBD")) ||
                     (dev.haveServiceUUID() && dev.isAdvertisingService(BLEUUID(SVC_UUID)));
        if (match) {
            BLEDevice::getScan()->stop();
            if (g_pFound) delete g_pFound;
            g_pFound = new BLEAdvertisedDevice(dev);
        }
    }
};

// 独立任务跑扫描/连接/重连，避免阻塞 UI 主循环
static void bleLinkTask(void *) {
    BLEDevice::init("XP-HOST");
    BLEScan *scan = BLEDevice::getScan();
    scan->setAdvertisedDeviceCallbacks(new HostScanCB());
    scan->setActiveScan(true);
    scan->setInterval(100);
    scan->setWindow(99);
    dbg("[ble] link task start, scanning XP-KBD\n");
    for (;;) {
        if (g_bleConnected) { vTaskDelay(pdMS_TO_TICKS(200)); continue; }
        if (g_pClient) { delete g_pClient; g_pClient = nullptr; }
        if (g_pFound) { delete g_pFound; g_pFound = nullptr; }
        scan->start(3, false);                 // 阻塞至多 3s，匹配到提前 stop
        if (g_pFound) {
            BLEClient *c = BLEDevice::createClient();
            c->setClientCallbacks(new HostClientCB());
            if (c->connect(g_pFound)) {
                BLERemoteService *svc = c->getService(BLEUUID(SVC_UUID));
                BLERemoteCharacteristic *tx = svc ? svc->getCharacteristic(BLEUUID(CHR_TX_UUID)) : nullptr;
                if (tx && tx->canNotify()) {
                    tx->registerForNotify(notifyCB);
                    g_pClient = c;
                    // 反方向：状态帧写给键盘副屏
                    BLERemoteCharacteristic *rx = svc->getCharacteristic(BLEUUID(CHR_RX_UUID));
                    g_kbdRx = (rx && (rx->canWriteNoResponse() || rx->canWrite())) ? rx : nullptr;
                    dbg("[ble] kbd status char %s\n", g_kbdRx ? "ok" : "missing");
                } else { delete c; }
            } else { delete c; }
            delete g_pFound; g_pFound = nullptr;
        }
        vTaskDelay(pdMS_TO_TICKS(100));
    }
}

// ---------- 桌面动作 ----------
static void audioStop();
static bool audioPlay(int idx);
static void audioTogglePause();
static void audioVolume(int delta);
static uint8_t spkVol();
static uint32_t audioElapsedSec();
static void openNotepad()  { if (g_openMask & appBit(APP_NOTEPAD)) { appActivate(APP_NOTEPAD); return; } g_noteScroll = 0; appActivate(APP_NOTEPAD); }
static void openAbout()    { appActivate(APP_ABOUT); }
static void closeApp()     { if (g_activeApp == APP_MUSIC) audioStop(); appCloseCurrent(); g_focusIcon = ICON_NOTEPAD; }

static void setStatus(const char *m) {
    g_statusMsg = m;
    g_statusUntil = millis() + 2500;
    g_dirty = true;
    g_forceFull = true;   // 状态行跨窗口/任务栏，整屏刷
}

static void moveFocus(int dir) {
    g_focusIcon += dir;
    if (g_focusIcon < 0) g_focusIcon = ICON_COUNT - 1;
    if (g_focusIcon >= ICON_COUNT) g_focusIcon = 0;
    g_dirty = true;
}

// 两列网格焦点移动：左右移列(±1)，上下移行(±2)
static void moveFocusGrid(int dx, int dy) {
    int col = g_focusIcon % 2, row = g_focusIcon / 2;
    int rows = (ICON_COUNT + 1) / 2;
    col += dx; row += dy;
    if (col < 0) col = 0; if (col > 1) col = 1;
    if (row < 0) row = 0; if (row >= rows) row = rows - 1;
    int idx = row * 2 + col;
    if (idx >= ICON_COUNT) idx = ICON_COUNT - 1;
    g_focusIcon = idx;
    g_dirty = true;
}

static void scanDir(const String &path);
static void openFiles();
static void filesMove(int dir);
static void filesEnter();
static void filesDelete();
static void openTrash();
static void trashMove(int dir);
static void trashRestore();
static void trashDeletePerm();
static void openNetwork();
static void startDial();
static bool soundStart(const char *path);
static const char *sndPick(const char *canon, const char *alt);
static void shutdownScreen(const char *line);
static void playShutdownSound(uint32_t capMs);
static bool soundBusy();
static void soundStop();
static void saverStop();
static void saverStart();
static String &netFieldRef();
static void openMusic();
static void audioStop();
static void openQQ();
static void openCalc();
static void openCmd();
static void handleCmdKey(const frame_t &f);
static String cmdExec(const String &line);
static void cmdHistMove(int dir);
static void cmdPrint(const String &s);

static void activateIcon(int i) {
    if (i == ICON_NOTEPAD) { openNotepad(); return; }
    if (i == ICON_COMPUTER) { openAbout(); return; }
    if (i == ICON_DOCS)     { openFiles(); return; }
    if (i == ICON_NETWORK)  { openNetwork(); return; }
    if (i == ICON_MUSIC)    { openMusic(); return; }
    if (i == ICON_TRASH)    { openTrash(); return; }
    if (i == ICON_QQ)       { openQQ(); return; }
    setStatus((String(ICON_LABEL[i]) + ": app not in M3").c_str());
}

// 方向键层（2026-12-09 反转）：默认就是方向，Fn+这些键才输入符号。
// 用户要求：方向键用得多，不该每次都按 Fn；输入 ; , . / 时按 Fn。
// coord=(row<<4)|col。
//   2,11 ';'  -> UP     3,10 ',' -> LEFT
//   3,11 '.'  -> DOWN   3,12 '/' -> RIGHT
static uint8_t coordArrow(uint8_t coord) {
    switch (coord) {
        case 0x2B: return XP_UP;     // row2 col11  ;
        case 0x3A: return XP_LEFT;   // row3 col10  ,
        case 0x3B: return XP_DOWN;    // row3 col11  .
        case 0x3C: return XP_RIGHT;   // row3 col12  /
        default:   return 0;
    }
}

// 每行可容纳字符数：客户区宽 (ww-12) / 6px 字宽
static int charsPerLine() {
    int avail = (M5.Display.width() - 32) - 12;
    return avail / 6;
}

// 按硬换行 \n + 宽度折行，生成可视行表 g_wrap
static void layoutWrap() {
    g_wrapCount = 0;
    int n = (int)g_text.length();
    int cpl = charsPerLine();
    int start = 0, col = 0;
    for (int i = 0; i <= n; i++) {
        if (i == n || g_text[i] == '\n') {
            if (g_wrapCount < MAX_WRAP) g_wrap[g_wrapCount++] = {start, col};
            start = i + 1; col = 0;
        } else {
            if (col == cpl) {
                if (g_wrapCount < MAX_WRAP) g_wrap[g_wrapCount++] = {start, col};
                start = i; col = 1;
            } else col++;
        }
    }
}

// 光标所在可视行号（找不到归到末行）
static int caretWrapLine() {
    for (int li = 0; li < g_wrapCount; li++) {
        int e = g_wrap[li].start + g_wrap[li].len;
        if (g_cursor <= e) return li;
    }
    return g_wrapCount - 1;
}

// 光标在当前可视行内的列偏移
static int caretColInLine() {
    int li = caretWrapLine();
    if (li < 0) return 0;
    return g_cursor - g_wrap[li].start;
}

// 上下移动：跳到上/下一可视行，按 g_targetCol 列对齐，超出行宽落行尾
static void caretUpDown(int dir) {
    layoutWrap();
    int li = caretWrapLine();
    if (li < 0) return;
    int target = li + dir;
    if (target < 0 || target >= g_wrapCount) return;
    int col = g_targetCol;
    if (col > g_wrap[target].len) col = g_wrap[target].len;
    g_cursor = g_wrap[target].start + col;
}

// Arduino(ESP32) String 无 insert，按 substring 重组实现光标处插入/删除
static void strInsertChar(int pos, char c) {
    g_text = g_text.substring(0, pos) + String(c) + g_text.substring(pos);
}
static void strInsertStr(int pos, const char *s) {
    g_text = g_text.substring(0, pos) + s + g_text.substring(pos);
}
static void strRemoveAt(int pos) {
    g_text = g_text.substring(0, pos) + g_text.substring(pos + 1);
}

// 方向键在记事本内移动光标
static void caretArrow(uint8_t arrow) {
    int n = (int)g_text.length();
    layoutWrap();
    switch (arrow) {
        case XP_LEFT:  if (g_cursor > 0) { g_cursor--; g_targetCol = caretColInLine(); } break;
        case XP_RIGHT: if (g_cursor < n) { g_cursor++; g_targetCol = caretColInLine(); } break;
        case XP_UP:    caretUpDown(-1); break;
        case XP_DOWN:  caretUpDown(1); break;
    }
}

// ---------- 按键路由 ----------
// ---------- 假QQ ----------
// 2026-12-09 改版：取消"发信息"独立页，聊天窗内联输入条（照 PC QQ 的布局）
#define QQ_PHRASE_COUNT 5
static const char *QQ_PHRASE[QQ_PHRASE_COUNT] = {"你好", "在吗", "吃饭了吗", "我想你", "收到回复"};
static int    g_qqStage = 0;   // 0 好友列表 1 聊天窗（含输入） 2 视频
static int    g_qqFocus = 0;   // 1 里：0 输入框 1 视频按钮
static int    g_qqPhrase = 0;
static String g_qqMsg   = "";

static void openQQ() { if (g_openMask & appBit(APP_QQ)) { appActivate(APP_QQ); return; } g_qqStage = 0; g_qqFocus = 0; appActivate(APP_QQ); }

static bool sendQQMessage(const String &text);   // 定义在 mountCard 之后（用 g_card）
static bool cameraInit();                        // 定义在 Web 服务之后
static bool cameraEnsure(pixformat_t fmt, framesize_t size);
static void webCam();
static void webHead();                           // /head?y=&p= 手动摆头（核对舵机）

static void qqSend() {
    String text = g_qqMsg.length() ? g_qqMsg : String(QQ_PHRASE[g_qqPhrase]);
    sendQQMessage(text);
    g_qqMsg = "";
}

static void qqBack() {
    if (g_qqStage > 0) { g_qqStage--; g_qqFocus = 0; g_dirty = true; }
    else closeApp();
}

static void qqArrow(uint8_t arrow) {
    if (g_qqStage == 1) {
        if (arrow == XP_LEFT)  g_qqFocus = 0;
        else if (arrow == XP_RIGHT) g_qqFocus = 1;
    }
    g_dirty = true;
}

static void qqEnter() {
    if (g_qqStage == 0) { g_qqStage = 1; g_qqFocus = 0; g_qqMsg = ""; }
    else if (g_qqStage == 1) {
        if (g_qqFocus == 0) qqSend();
        else { audioStop(); if (cameraInit()) g_qqStage = 2; else setStatus("QQ: 摄像头失败"); }
    }
    else if (g_qqStage == 2) { g_qqStage = 1; g_qqFocus = 0; }
    g_dirty = true;
}

// ---------- 开始菜单逻辑 ----------
static const int   START_APP[START_LEFT_N]   = {APP_NOTEPAD, APP_FILES, APP_MUSIC, APP_QQ, APP_CALC, APP_MINE, APP_CMD};
static const int   START_ICON[START_LEFT_N]  = {ICON_NOTEPAD, ICON_DOCS, ICON_MUSIC, ICON_QQ, ICON_CALC, ICON_MINE, ICON_CMD};
static const char *START_LABEL[START_LEFT_N] = {"记事本", "文件", "音乐", "QQ", "计算器", "扫雷", "命令提示符"};
static const char *START_RIGHT[START_RIGHT_N] = {"我的电脑", "重启", "关机"};

static void openMine();     // 定义在后面（扫雷段落）

// 开始菜单只重画自己那一块（整屏重画会把壁纸重推一遍，看起来像闪一下）
static bool g_menuDirty   = false;   // 菜单区域内容变了
static bool g_menuRestore = false;   // 菜单关掉了，要把压在下面的东西补回来
static int  g_menuDrawnSel = -1;     // 上次画菜单时的选中项（-1＝下次要整块画）
static const int MENU_X = 4, MENU_W = 216, MENU_H = 200;

static void startToggle() {
    g_startOpen = !g_startOpen;
    if (g_startOpen) { g_startSel = 0; g_menuDirty = true; g_menuDrawnSel = -1; }
    else             { g_menuRestore = true; g_menuDrawnSel = -1; }
    g_dirty = true;
}
static void startClose()  { g_startOpen = false; g_menuRestore = true; g_menuDrawnSel = -1; g_dirty = true; }

static void startNav(uint8_t arrow) {
    int col = g_startSel < START_LEFT_N ? 0 : 1;
    int row = col == 0 ? g_startSel : g_startSel - START_LEFT_N;
    if (arrow == XP_UP) row--;
    else if (arrow == XP_DOWN) row++;
    else if (arrow == XP_LEFT)  { if (col == 1) { col = 0; if (row >= START_LEFT_N)  row = START_LEFT_N - 1; } }
    else if (arrow == XP_RIGHT) { if (col == 0) { col = 1; if (row >= START_RIGHT_N) row = START_RIGHT_N - 1; } }
    int n = col == 0 ? START_LEFT_N : START_RIGHT_N;
    if (row < 0) row = 0; if (row >= n) row = n - 1;
    g_startSel = col == 0 ? row : START_LEFT_N + row;
    g_menuDirty = true; g_dirty = true;
}

static void startActivate() {
    if (g_startSel < START_LEFT_N) {
        int app = START_APP[g_startSel];
        startClose();
        switch (app) {
            case APP_NOTEPAD: openNotepad(); break;
            case APP_FILES:   openFiles();   break;
            case APP_MUSIC:   openMusic();   break;
            case APP_NETWORK: openNetwork(); break;
            case APP_TRASH:   openTrash();   break;
            case APP_QQ:      openQQ();      break;
            case APP_CALC:    openCalc();    break;
            case APP_MINE:    openMine();    break;
            case APP_CMD:     openCmd();     break;
        }
    } else {
        int r = g_startSel - START_LEFT_N;
        if (r == 0) { startClose(); openAbout(); }
        else if (r == 1) {                       // 重启：XP 关机画面 + 关机音
            startClose(); audioStop();
            shutdownScreen("正在重新启动...");
            playShutdownSound(9000);
            delay(400);
            ESP.restart();
        }
        else {                                   // 关机：XP 关机画面 + 关机音，再息屏
            startClose(); audioStop();
            shutdownScreen("正在关机...");
            playShutdownSound(9000);
            delay(500);
            g_powerOff = true;
            M5.Display.sleep();
        }
    }
}

static void handleStartKey(const frame_t &f) {
    bool fn = f.mods & MOD_FN;
    uint8_t k = f.key;
    uint8_t a = coordArrow(f.coord);
    if (!fn && a) { startNav(a); return; }          // 方向键默认生效
    if (k == XP_ENTER) { startActivate(); return; }
    if (k == XP_ESC || k == '`' || k == '~')   { startClose(); return; }
    if (k == XP_UP || k == XP_DOWN || k == XP_LEFT || k == XP_RIGHT) { startNav(k); return; }
}

// ---------- XP 计算器 ----------
static String g_calcDisp = "0";
static double g_calcPend = 0;
static char   g_calcOp   = 0;
static bool   g_calcNew  = true;
static bool   g_calcErr  = false;
static int    g_calcSel  = 0;
static const char *CALC_BTN[20] = {"C","CE","<","/","7","8","9","*","4","5","6","-","1","2","3","+","+/-","0",".","="};

static void openCalc() { appActivate(APP_CALC); }
static double calcCur() { return g_calcDisp.toDouble(); }
static void calcShow(double v) {
    char b[24]; snprintf(b, sizeof b, "%.10g", v);
    g_calcDisp = b;
    if (g_calcDisp.length() > 14) g_calcDisp = g_calcDisp.substring(0, 14);
}
static double calcApply(double a, double b, char op) {
    switch (op) {
        case '+': return a + b;
        case '-': return a - b;
        case '*': return a * b;
        case '/': if (b == 0) { g_calcErr = true; return 0; } return a / b;
    }
    return b;
}
static void calcPress(int i) {
    if (g_calcErr && i != 0) return;
    char c = CALC_BTN[i][0];
    if (i == 0) { g_calcDisp = "0"; g_calcPend = 0; g_calcOp = 0; g_calcNew = true; g_calcErr = false; }
    else if (i == 1) { g_calcDisp = "0"; g_calcNew = true; }
    else if (i == 2) { if (!g_calcNew && g_calcDisp.length() > 1) g_calcDisp.remove(g_calcDisp.length() - 1); else { g_calcDisp = "0"; g_calcNew = true; } }
    else if (i == 16) { if (g_calcDisp.startsWith("-")) g_calcDisp.remove(0, 1); else if (g_calcDisp != "0") g_calcDisp = "-" + g_calcDisp; }
    else if (i == 18) { if (g_calcNew) { g_calcDisp = "0."; g_calcNew = false; } else if (g_calcDisp.indexOf('.') < 0) g_calcDisp += "."; }
    else if (i == 19) { if (g_calcOp) { double r = calcApply(g_calcPend, calcCur(), g_calcOp); if (g_calcErr) g_calcDisp = "Error"; else calcShow(r); g_calcOp = 0; g_calcNew = true; } }
    else if (c == '/' || c == '*' || c == '-' || c == '+') {
        if (g_calcOp && !g_calcNew) {
            double r = calcApply(g_calcPend, calcCur(), g_calcOp);
            if (g_calcErr) { g_calcDisp = "Error"; g_calcOp = 0; g_calcNew = true; g_dirty = true; return; }
            calcShow(r); g_calcPend = r;
        } else g_calcPend = calcCur();
        g_calcOp = c; g_calcNew = true;
    }
    else { if (g_calcNew) { g_calcDisp = String(c); g_calcNew = false; } else if (g_calcDisp.length() < 14) g_calcDisp += c; }
    g_dirty = true;
}
static void calcNav(uint8_t a) {
    int col = g_calcSel % 4, row = g_calcSel / 4;
    if (a == XP_UP) row--; else if (a == XP_DOWN) row++;
    else if (a == XP_LEFT) col--; else if (a == XP_RIGHT) col++;
    if (row < 0) row = 0; if (row > 4) row = 4;
    if (col < 0) col = 0; if (col > 3) col = 3;
    g_calcSel = row * 4 + col; g_dirty = true;
}
static void calcKey(uint8_t k) {
    int idx = -1;
    if (k >= '0' && k <= '9') { for (int i = 0; i < 20; i++) if (CALC_BTN[i][0] == (char)k && CALC_BTN[i][1] == 0) { idx = i; break; } }
    else if (k == '.') idx = 18; else if (k == '+') idx = 15; else if (k == '-') idx = 11;
    else if (k == '*') idx = 7;  else if (k == '/') idx = 3;
    else if (k == '=' || k == XP_ENTER) idx = 19; else if (k == XP_BKSP) idx = 2;
    else if (k == 'c' || k == 'C') idx = 0;
    if (idx >= 0) { g_calcSel = idx; calcPress(idx); }
}
static void handleCalcKey(const frame_t &f) {
    bool ctrl = f.mods & MOD_CTRL, fn = f.mods & MOD_FN;
    uint8_t k = f.key;
    if (ctrl) { if (k == 'w' || k == 'W') closeApp(); else if (k == 'm' || k == 'M') appMinimize(); return; }
    uint8_t a = coordArrow(f.coord);
    if (!fn && a) { calcNav(a); return; }           // 方向键默认生效
    if (k == XP_UP || k == XP_DOWN || k == XP_LEFT || k == XP_RIGHT) { calcNav(k); return; }
    if (k == XP_ENTER) { calcPress(g_calcSel); return; }
    calcKey(k);
}

// ---------- 扫雷（9×9，10 雷） ----------
#define MW 9
#define MH 9
#define MN 10

static uint8_t  g_mMine[MW * MH];    // 1=有雷
static uint8_t  g_mOpen[MW * MH];    // 1=已翻开
static uint8_t  g_mFlag[MW * MH];    // 1=插旗
static uint8_t  g_mCnt[MW * MH];     // 周围雷数
static int      g_mcx = 4, g_mcy = 4;
static bool     g_mPlaced = false, g_mDead = false, g_mWin = false;
static uint32_t g_mT0 = 0, g_mEnd = 0;
static int      g_mOpened = 0;

static void mineReset() {
    memset(g_mMine, 0, sizeof g_mMine);
    memset(g_mOpen, 0, sizeof g_mOpen);
    memset(g_mFlag, 0, sizeof g_mFlag);
    memset(g_mCnt,  0, sizeof g_mCnt);
    g_mPlaced = false; g_mDead = false; g_mWin = false;
    g_mcx = 4; g_mcy = 4; g_mOpened = 0;
    g_mT0 = millis(); g_mEnd = 0;
    g_dirty = true;
}
static void openMine() { appActivate(APP_MINE); mineReset(); }

// 首点之后才布雷，且首点周围 3x3 不放雷（XP 扫雷同款规则）
static void minePlace(int sx, int sy) {
    int placed = 0;
    while (placed < MN) {
        int i = (int)(random(MW * MH));
        if (g_mMine[i]) continue;
        int x = i % MW, y = i / MW;
        if (abs(x - sx) <= 1 && abs(y - sy) <= 1) continue;
        g_mMine[i] = 1; placed++;
    }
    for (int y = 0; y < MH; y++)
        for (int x = 0; x < MW; x++) {
            int c = 0;
            for (int dy = -1; dy <= 1; dy++)
                for (int dx = -1; dx <= 1; dx++) {
                    int nx = x + dx, ny = y + dy;
                    if (nx < 0 || ny < 0 || nx >= MW || ny >= MH) continue;
                    if (g_mMine[ny * MW + nx]) c++;
                }
            g_mCnt[y * MW + x] = (uint8_t)c;
        }
    g_mPlaced = true;
}

// 翻开（0 格自动扩散），用显式栈不用递归
static void mineOpen(int x, int y) {
    static uint8_t st[512];
    int sp = 0;
    st[sp++] = (uint8_t)(y * MW + x);
    while (sp) {
        int i = st[--sp];
        if (g_mOpen[i] || g_mFlag[i]) continue;
        g_mOpen[i] = 1; g_mOpened++;
        if (g_mMine[i]) { g_mDead = true; g_mEnd = millis(); continue; }
        if (g_mCnt[i] == 0) {
            int cx = i % MW, cy = i / MW;
            for (int dy = -1; dy <= 1; dy++)
                for (int dx = -1; dx <= 1; dx++) {
                    int nx = cx + dx, ny = cy + dy;
                    if (nx < 0 || ny < 0 || nx >= MW || ny >= MH) continue;
                    int ni = ny * MW + nx;
                    if (!g_mOpen[ni] && !g_mFlag[ni] && sp < 510) st[sp++] = (uint8_t)ni;
                }
        }
    }
    if (!g_mDead && g_mOpened >= MW * MH - MN) { g_mWin = true; g_mEnd = millis(); }
}

static void mineMove(uint8_t a) {
    if (a == XP_UP) g_mcy--;
    else if (a == XP_DOWN) g_mcy++;
    else if (a == XP_LEFT) g_mcx--;
    else if (a == XP_RIGHT) g_mcx++;
    if (g_mcx < 0) g_mcx = 0;
    if (g_mcx > MW - 1) g_mcx = MW - 1;
    if (g_mcy < 0) g_mcy = 0;
    if (g_mcy > MH - 1) g_mcy = MH - 1;
    g_dirty = true;
}

static void mineAct() {                       // Enter：翻格 / 结束后重开
    if (g_mDead || g_mWin) { mineReset(); return; }
    int i = g_mcy * MW + g_mcx;
    if (g_mFlag[i] || g_mOpen[i]) return;
    if (!g_mPlaced) { minePlace(g_mcx, g_mcy); g_mT0 = millis(); }
    mineOpen(g_mcx, g_mcy);
    g_dirty = true;
}

static void mineFlag() {                      // F：插旗 / 拔旗
    if (g_mDead || g_mWin) { mineReset(); return; }
    int i = g_mcy * MW + g_mcx;
    if (g_mOpen[i]) return;
    g_mFlag[i] = g_mFlag[i] ? 0 : 1;
    g_dirty = true;
}

static void handleMineKey(const frame_t &f) {
    bool ctrl = f.mods & MOD_CTRL, fn = f.mods & MOD_FN;
    uint8_t k = f.key;
    if (ctrl) { if (k == 'w' || k == 'W') closeApp(); else if (k == 'm' || k == 'M') appMinimize(); return; }
    uint8_t a = coordArrow(f.coord);
    if (!fn && a) { mineMove(a); return; }
    if (k == XP_UP || k == XP_DOWN || k == XP_LEFT || k == XP_RIGHT) { mineMove(k); return; }
    if (k == XP_ENTER) { mineAct(); return; }
    if (k == 'f' || k == 'F') { mineFlag(); return; }
    if (k == 'r' || k == 'R') { mineReset(); return; }
}

// 方向键在各应用里的行为（默认层直接调这里，无需 Fn）
static void appArrow(uint8_t a) {
    if (g_activeApp == APP_DESKTOP) {
        if (a == XP_UP)         moveFocusGrid(0, -1);
        else if (a == XP_DOWN)  moveFocusGrid(0, 1);
        else if (a == XP_LEFT)  moveFocusGrid(-1, 0);
        else if (a == XP_RIGHT) moveFocusGrid(1, 0);
    } else if (g_activeApp == APP_NOTEPAD) {
        caretArrow(a);
    } else if (g_activeApp == APP_FILES) {
        if (a == XP_UP)   filesMove(-1);
        else if (a == XP_DOWN) filesMove(1);
    } else if (g_activeApp == APP_TRASH) {
        if (a == XP_UP)   trashMove(-1);
        else if (a == XP_DOWN) trashMove(1);
    } else if (g_activeApp == APP_NETWORK) {
        if (g_apCount) {                       // 有候选列表时，上下先选 AP
            if (a == XP_UP)        g_apSel = (g_apSel + g_apCount - 1) % g_apCount;
            else if (a == XP_DOWN) g_apSel = (g_apSel + 1) % g_apCount;
            else                   g_netField = (g_netField + 1) % 2;
        } else {
            if (a == XP_UP)        g_netField = 0;
            else if (a == XP_DOWN) g_netField = 1;
            else                   g_netField = (g_netField + 1) % 2;
        }
    } else if (g_activeApp == APP_MUSIC) {
        if (a == XP_UP)         { if (g_mp3Index > 0) g_mp3Index--; }
        else if (a == XP_DOWN)  { if (g_mp3Index < g_mp3Count - 1) g_mp3Index++; }
        else if (a == XP_LEFT)  { g_trackReq--; g_musicPartial = false; }
        else if (a == XP_RIGHT) { g_trackReq++; g_musicPartial = false; }
    } else if (g_activeApp == APP_QQ) {
        qqArrow(a);
    } else if (g_activeApp == APP_MINE) {
        mineMove(a);
    }
    g_dirty = true;
}

static void handleKey(const frame_t &f) {
    if (f.state == 0) return;
    g_lastActMs = millis();          // 任何按键都算活动，屏幕保护靠这个计时
    if (g_saverOn) { saverStop(); return; }   // 屏保时第一下按键只负责唤醒
    bool ctrl = f.mods & MOD_CTRL;
    bool alt  = f.mods & MOD_ALT;
    bool fn   = f.mods & MOD_FN;
    uint8_t k = f.key;

    // 息屏休眠：任意键唤醒
    if (g_powerOff) { g_powerOff = false; M5.Display.wakeup(); g_forceFull = true; g_dirty = true; return; }
    // 开始菜单开着时按键全归菜单
    if (g_startOpen) { handleStartKey(f); return; }
    // 计算器独立按键路由
    if (g_activeApp == APP_CALC) { handleCalcKey(f); return; }
    if (g_activeApp == APP_MINE) { handleMineKey(f); return; }
    if (g_activeApp == APP_CMD)  { handleCmdKey(f);  return; }   // 命令提示符自管按键（含方向=历史）

    // 方向键：默认层直接出方向（2026-12-09 反转）。Fn+; , . / 才是输入符号。
    // 之所以在主机侧做，是因为方向语义和各应用的响应都在这里，键盘端只透传原码。
    if (!fn) {
        uint8_t arrow = coordArrow(f.coord);
        if (arrow) { appArrow(arrow); return; }
    }
    if (alt) {
        if (k == XP_TAB) appCycle((f.mods & MOD_SHIFT) ? -1 : 1);
        return;
    }

    bool inNote = (g_activeApp == APP_NOTEPAD);
    // Ctrl 快捷键：N 清空新建记事本（仅记事本），W 关闭当前应用回桌面
    if (ctrl) {
        if (k == 'n' || k == 'N') { if (inNote) { g_text = ""; g_cursor = 0; g_noteScroll = 0; } }
        else if (k == 'w' || k == 'W') { if (g_activeApp == APP_QQ) qqBack(); else closeApp(); }
        else if (k == 'm' || k == 'M') { appMinimize(); }
        else if (k == XP_ESC || k == '`' || k == '~' || k == 0x00) { startToggle(); }   // 键盘无 ESC：Ctrl+` / Ctrl+Opt 代
        else if (k == 's' || k == 'S') { if (g_activeApp == APP_MUSIC) audioStop(); }
        else if (k == 'd' || k == 'D') {
            if (g_activeApp == APP_FILES) filesDelete();
            else if (g_activeApp == APP_TRASH) trashDeletePerm();
        }
        return;
    }

    // 无修饰键
    switch (k) {
        case XP_UP: case XP_DOWN: case XP_LEFT: case XP_RIGHT:
            appArrow(k);
            return;
        case XP_ENTER:
            if (g_activeApp == APP_DESKTOP) activateIcon(g_focusIcon);
            else if (g_activeApp == APP_FILES) filesEnter();
            else if (g_activeApp == APP_TRASH) trashRestore();
            else if (g_activeApp == APP_QQ) qqEnter();
            else if (g_activeApp == APP_NETWORK) {
                if (g_netField == 0 && g_apCount) {       // 先选一个附近网络，填进用户名
                    g_netUser = g_apSsid[g_apSel];
                    g_netField = 1;
                    dbg("[net] pick ap %s\n", g_netUser.c_str());
                }
                else if (g_netField == 0) g_netField = 1;
                else { g_netAutoPending = false; startDial(); }   // 手动拨号优先，别被开机自动拨号顶掉
            }
            else if (g_activeApp == APP_MUSIC) audioPlay(g_mp3Index);
            else if (inNote && g_text.length() < TEXT_MAX) { strInsertChar(g_cursor, '\n'); g_cursor++; }
            break;
        case XP_BKSP:
            if (inNote && g_cursor > 0) { strRemoveAt(g_cursor - 1); g_cursor--; }
            else if (g_activeApp == APP_NETWORK) {
                String &s = netFieldRef(); if (s.length()) s.remove(s.length() - 1);
            }
            else if (g_activeApp == APP_QQ && g_qqStage == 1 && g_qqFocus == 0 && g_qqMsg.length()) {
                g_qqMsg.remove(g_qqMsg.length() - 1);
            }
            break;
        case XP_TAB:
            if (inNote && g_text.length() < TEXT_MAX) { strInsertStr(g_cursor, "  "); g_cursor += 2; }
            else if (g_activeApp == APP_NETWORK) { g_netField = (g_netField + 1) % 2; }
            break;
        case 0x20:  // 空格：音乐暂停/继续；记事本插空格
            if (g_activeApp == APP_MUSIC) audioTogglePause();
            else if (inNote && g_text.length() < TEXT_MAX) { strInsertChar(g_cursor, ' '); g_cursor++; }
            else if (g_activeApp == APP_QQ && g_qqStage == 1 && g_qqFocus == 0 && g_qqMsg.length() < 60) g_qqMsg += ' ';
            break;
        default:
            if (g_activeApp == APP_MUSIC) {
                if (k == '-' || k == '_') audioVolume(-16);
                else if (k == '=' || k == '+') audioVolume(16);
            } else if (inNote && k >= 0x20 && k < 0x7F && g_text.length() < TEXT_MAX) {
                strInsertChar(g_cursor, (char)k);
                g_cursor++;
            } else if (g_activeApp == APP_NETWORK && k >= 0x20 && k < 0x7F) {
                netFieldRef() += (char)k;
            } else if (g_activeApp == APP_QQ && g_qqStage == 1 && g_qqFocus == 0 && k >= 0x20 && k < 0x7F && g_qqMsg.length() < 60) {
                g_qqMsg += (char)k;
            }
            break;
    }
    g_dirty = true;
}

// ---------- 内部自测（串口发 't' 触发，不经过物理键盘） ----------
static frame_t mkKey(uint8_t key, uint8_t mods, uint8_t state) {
    frame_t f{};
    f.magic = FRAME_MAGIC; f.type = FRAME_KEY; f.mods = mods; f.key = key;
    f.state = state; f.seq = 0; f.coord = 0xFF; f.raw = key;
    return f;
}

static void selfTest() {
    Serial.println("[selftest] === begin ===");
    g_text = ""; g_cursor = 0; g_targetCol = 0; openNotepad();
    for (int i = 0; i < 50; i++) handleKey(mkKey('a' + (i % 26), 0, 1));
    layoutWrap();
    Serial.printf("[selftest] textlen=%d wrapLines=%d cpl=%d\n", g_text.length(), g_wrapCount, charsPerLine());
    for (int li = 0; li < g_wrapCount; li++)
        Serial.printf("[selftest] line%d start=%d len=%d\n", li, g_wrap[li].start, g_wrap[li].len);
    // 左移 2 格设目标列=2，再 UP/DOWN 验证列对齐
    handleKey(mkKey(XP_LEFT, 0, 1));
    handleKey(mkKey(XP_LEFT, 0, 1));
    Serial.printf("[selftest] LEFTx2 cursor=%d col=%d targetCol=%d\n", g_cursor, caretColInLine(), g_targetCol);
    handleKey(mkKey(XP_UP, 0, 1));
    Serial.printf("[selftest] UP   cursor=%d col=%d\n", g_cursor, caretColInLine());
    handleKey(mkKey(XP_DOWN, 0, 1));
    Serial.printf("[selftest] DOWN cursor=%d col=%d\n", g_cursor, caretColInLine());
    for (int i = 0; i < 5; i++) handleKey(mkKey(XP_BKSP, 0, 1));
    Serial.printf("[selftest] Bkspx5 text=\"%s\" len=%d cursor=%d\n", g_text.c_str(), g_text.length(), g_cursor);
    Serial.println("[selftest] === end ===");
}

// ---------- SD 卡探测（只读，批次 B 前置验证） ----------
static fs::FS* g_card = nullptr;

static fs::FS* mountCard() {
#if defined(SOC_SDMMC_HOST_SUPPORT)
    if (M5.hasSDMMC()) {
        if (!SD_MMC.setPins(M5.getPin(m5::pin_name_t::sd_mmc_clk), M5.getPin(m5::pin_name_t::sd_mmc_cmd),
                            M5.getPin(m5::pin_name_t::sd_mmc_d0), M5.getPin(m5::pin_name_t::sd_mmc_d1),
                            M5.getPin(m5::pin_name_t::sd_mmc_d2), M5.getPin(m5::pin_name_t::sd_mmc_d3)))
            return nullptr;
        return SD_MMC.begin("/sdcard", false) ? (fs::FS*)&SD_MMC : nullptr;
    }
#endif
    int cs = M5.getPin(m5::pin_name_t::sd_spi_cs);
    if (cs < 0) cs = GPIO_NUM_4;
    if (M5.hasSD())
        SPI.begin(M5.getPin(m5::pin_name_t::sd_spi_sclk), M5.getPin(m5::pin_name_t::sd_spi_miso),
                  M5.getPin(m5::pin_name_t::sd_spi_mosi), cs);
    return SD.begin(cs, SPI, 25000000) ? (fs::FS*)&SD : nullptr;
}

// ---------- 板载收件箱（Chan 自己当服务器，同网浏览器可看） ----------
#define QQ_INBOX_MAX 20
static String g_qqTs[QQ_INBOX_MAX];
static String g_qqText[QQ_INBOX_MAX];
static bool   g_qqFromWeb[QQ_INBOX_MAX];
static int    g_qqInboxCount = 0;

static String inboxLine(int i) {
    return g_qqTs[i] + (g_qqFromWeb[i] ? " buddy: " : " 我: ") + g_qqText[i];
}

static void qqInboxAdd(const String &text, bool fromWeb = false) {
    char ts[16];
    time_t now = time(nullptr);
    struct tm tmv;
    if (now > 100000 && localtime_r(&now, &tmv)) snprintf(ts, sizeof ts, "%02d:%02d", tmv.tm_hour, tmv.tm_min);
    else snprintf(ts, sizeof ts, "%lus", (unsigned long)(millis() / 1000));
    if (g_qqInboxCount < QQ_INBOX_MAX) {
        g_qqTs[g_qqInboxCount] = ts; g_qqText[g_qqInboxCount] = text; g_qqFromWeb[g_qqInboxCount] = fromWeb;
        g_qqInboxCount++;
    } else {
        for (int i = 1; i < QQ_INBOX_MAX; i++) { g_qqTs[i-1]=g_qqTs[i]; g_qqText[i-1]=g_qqText[i]; g_qqFromWeb[i-1]=g_qqFromWeb[i]; }
        g_qqTs[QQ_INBOX_MAX-1]=ts; g_qqText[QQ_INBOX_MAX-1]=text; g_qqFromWeb[QQ_INBOX_MAX-1]=fromWeb;
    }
    dbg("[qq] inbox+ %s (n=%d)\n", inboxLine(g_qqInboxCount-1).c_str(), g_qqInboxCount);
    g_dirty = true; g_forceFull = true;   // Chan 聊天窗同步显示
}

// 发信息：读 /qq.conf(url/token/mode)，默认 raw 指本机接收端
static bool sendQQMessage(const String &text) {
    if (WiFi.status() != WL_CONNECTED) { setStatus("QQ: 先拨号联网"); return false; }
    String url = "http://192.168.4.2:8080/qq", token = "", mode = "local";
    if (!g_card) g_card = mountCard();
    if (g_card) {
        File f = g_card->open("/qq.conf");
        if (f) {
            while (f.available()) {
                String ln = f.readStringUntil('\n'); ln.trim();
                int eq = ln.indexOf('=');
                if (eq > 0) {
                    String k = ln.substring(0, eq), v = ln.substring(eq + 1); v.trim();
                    if (k == "url") url = v; else if (k == "token") token = v; else if (k == "mode") mode = v;
                }
            }
            f.close();
        }
    }
    HTTPClient http; http.setTimeout(5000);
    int code = -1;
    if (mode == "local") {          // 板载收件箱，无需电脑/外网
        qqInboxAdd(text);
        setStatus("QQ: 已发送");
        return true;
    } else if (mode == "pushplus") {
        http.begin("http://www.pushplus.plus/send");
        http.addHeader("Content-Type", "application/json");
        code = http.POST("{\"token\":\"" + token + "\",\"title\":\"StackChan\",\"content\":\"" + text + "\",\"template\":\"txt\"}");
    } else if (mode == "serverchan") {
        WiFiClientSecure cli; cli.setInsecure();
        http.begin(cli, "https://sctapi.ftqq.com/" + token + ".send");
        http.addHeader("Content-Type", "application/x-www-form-urlencoded");
        code = http.POST("title=" + text + "&desp=" + text);
    } else {
        http.begin(url);
        http.addHeader("Content-Type", "text/plain");
        code = http.POST(text);
    }
    http.end();
    dbg("[qq] send mode=%s code=%d text=%s\n", mode.c_str(), code, text.c_str());
    if (code == 200) { setStatus("QQ: 已发送"); return true; }
    setStatus("QQ: 发送失败");
    return false;
}

// ---------- 板载 Web 服务：同网浏览器开 http://<chan-ip>/ 或 http://chan.local/ ----------
static WebServer g_web(80);

static const char QQ_PAGE[] PROGMEM = R"rawliteral(<!doctype html><html><head><meta charset=utf-8>
<meta name=viewport content="width=device-width,initial-scale=1"><title>QQ - buddy</title><style>
*{box-sizing:border-box;margin:0;padding:0}
body{font-family:"Microsoft YaHei",sans-serif;background:#e8eef5;height:100vh;display:flex;align-items:center;justify-content:center}
.qq{width:760px;max-width:96vw;height:560px;max-height:92vh;background:#fff;border-radius:8px;box-shadow:0 8px 30px rgba(0,0,0,.18);display:flex;overflow:hidden}
.side{width:200px;background:#fafafa;border-right:1px solid #e0e0e0}
.side .hd{padding:14px;background:linear-gradient(#37b3f0,#12a0e0);color:#fff;font-weight:bold}
.ct{display:flex;align-items:center;padding:12px;background:#d9ecf9}
.av{width:40px;height:40px;border-radius:50%;background:#12b7f5;color:#fff;display:flex;align-items:center;justify-content:center;font-weight:bold;margin-right:10px;position:relative;flex:none}
.av .dot{position:absolute;right:-1px;bottom:-1px;width:10px;height:10px;border-radius:50%;background:#3ddc84;border:2px solid #fff}
.nm{font-size:14px;color:#333}.st{font-size:12px;color:#999}
.main{flex:1;display:flex;flex-direction:column;min-width:0}
.mhd{padding:12px 16px;border-bottom:1px solid #eee;font-size:15px;color:#333;display:flex;justify-content:space-between;align-items:center}
.mhd .sub{font-size:12px;color:#999}
.mhd .vbtn{background:#f0f6fb;border:1px solid #cfe3f3;color:#0d8fd0;border-radius:6px;padding:5px 12px;font-size:12px;cursor:pointer}
.mhd .vbtn:hover{background:#e2f0fa}
.msgs{flex:1;overflow-y:auto;padding:16px;background:#f5f6f7}
.row{display:flex;margin-bottom:12px}.row.me{justify-content:flex-end}
.bub{max-width:70%;padding:9px 12px;border-radius:8px;font-size:14px;line-height:1.5;word-break:break-all}
.row.hb .bub{background:#fff;border:1px solid #e3e3e3;color:#333;border-top-left-radius:2px}
.row.me .bub{background:#12b7f5;color:#fff;border-top-right-radius:2px}
.tm{font-size:11px;color:#b0b0b0;text-align:center;margin:0 0 10px}
.bar{border-top:1px solid #eee;padding:10px;display:flex;gap:8px;background:#fff}
.bar input{flex:1;border:1px solid #dcdcdc;border-radius:6px;padding:10px;font-size:14px;outline:none;min-width:0}
.bar input:focus{border-color:#12b7f5}
.bar button{background:#12b7f5;color:#fff;border:none;border-radius:6px;padding:0 22px;font-size:14px;cursor:pointer}
.bar button:hover{background:#0ea5e0}
#cam{position:fixed;inset:0;background:rgba(10,14,20,.82);display:none;align-items:center;justify-content:center;z-index:9}
#cam.on{display:flex}
#cam .box{background:#15181d;border-radius:10px;padding:12px;text-align:center;box-shadow:0 10px 40px rgba(0,0,0,.5)}
#cam canvas{width:400px;height:300px;image-rendering:pixelated;background:#000;border-radius:6px;display:block}
#cam .tip{color:#9aa4b2;font-size:12px;margin-top:10px}
#cam .cm{display:flex;gap:6px;justify-content:center;margin-top:8px}
#cam .cm button{background:#232833;color:#9fb0c6;border:1px solid #333a48;border-radius:6px;padding:5px 10px;font-size:12px;cursor:pointer}
#cam .cm button.on{background:#12b7f5;border-color:#12b7f5;color:#fff}
#cam .x{color:#cbd5e1;font-size:12px;margin-top:6px;cursor:pointer;text-decoration:underline}
</style></head><body><div class=qq>
<div class=side><div class=hd>消息</div>
<div class=ct><div class=av>H<span class=dot></span></div><div><div class=nm>buddy</div><div class=st>在线</div></div></div></div>
<div class=main><div class=mhd><span>buddy</span><span style="display:flex;gap:10px;align-items:center"><span class=sub id=ip>StackChan 在线</span><button class=vbtn id=vid>视频</button></span></div>
<div class=msgs id=msgs></div>
<div class=bar><input id=inp placeholder="输入消息，Enter 发送" autocomplete=off><button id=send>发送</button></div>
</div></div>
<div id=cam><div class=box><canvas id=cimg width=160 height=120></canvas>
<div class=tip><span id=cfps>连接中…</span></div>
<div class=cm><button data-m="160,120,0" class=on>160×120</button><button data-m="128,96,0">128×96</button><button data-m="96,72,1">96×72 灰度</button></div>
<div class=x id=camx>关闭</div></div></div>
<script>
var msgs=document.getElementById('msgs'),inp=document.getElementById('inp');
document.getElementById('ip').textContent=location.host+' 在线';
function esc(s){var d=document.createElement('div');d.textContent=s;return d.innerHTML;}
function render(a){var atBottom=msgs.scrollHeight-msgs.scrollTop-msgs.clientHeight<40;var h='',lastT='';
a.forEach(function(m){if(m.t!=lastT){h+='<div class=tm>'+esc(m.t)+'</div>';lastT=m.t;}
h+='<div class="row '+(m.d?'me':'hb')+'"><div class=bub>'+esc(m.m)+'</div></div>';});
msgs.innerHTML=h||'<div class=tm>暂无消息</div>';if(atBottom)msgs.scrollTop=msgs.scrollHeight;}
function rd(){fetch('/api').then(function(r){return r.json();}).then(render);}
function send(){var v=inp.value.trim();if(!v)return;inp.value='';
fetch('/qq',{method:'POST',headers:{'Content-Type':'application/x-www-form-urlencoded'},body:'msg='+encodeURIComponent(v)}).then(rd);}
document.getElementById('send').onclick=send;
inp.onkeydown=function(e){if(e.key==='Enter')send();};
var camOn=false,camGen=0,CW=160,CH=120,CG=0,cv=document.getElementById('cimg'),cx=cv.getContext('2d');
function drawFrame(u,w,h,g){var n=w*h,img=cx.createImageData(w,h),d=img.data;
if(g){for(var i=0,j=0;i<n;i++){var v=u[i];d[j++]=v;d[j++]=v;d[j++]=v;d[j++]=255;}}
else{for(var i=0,j=0;i<n;i++){var v=(u[i*2]<<8)|u[i*2+1];d[j++]=(v>>11&31)*255/31|0;d[j++]=(v>>5&63)*255/63|0;d[j++]=(v&31)*255/31|0;d[j++]=255;}}
cx.putImageData(img,0,0);}
function camMode(w,h,g){CW=w;CH=h;CG=g;cv.width=w;cv.height=h;
var bs=document.querySelectorAll('#cam .cm button');
for(var i=0;i<bs.length;i++){var m=bs[i].getAttribute('data-m').split(',');bs[i].className=(+m[0]===w&&+m[1]===h&&+m[2]===g)?'on':'';}
if(camOn){camGen++;camLoop(camGen);}}
async function camLoop(gen){
 if(!camOn||gen!==camGen)return;
 var fpsEl=document.getElementById('cfps');fpsEl.textContent='连接中…';
 try{
  var r=await fetch('/cam.stream?w='+CW+'&h='+CH+(CG?'&gray=1':''),{cache:'no-store'});
  if(!r.ok||!r.body)throw 0;
  var rd=r.body.getReader(),buf=new Uint8Array(0),cnt=0,t0=performance.now();
  for(;;){
   var st=await rd.read();
   if(st.done)break;
   if(!camOn||gen!==camGen){try{rd.cancel();}catch(e){}return;}
   var ch=st.value;
   if(buf.length){var nb=new Uint8Array(buf.length+ch.length);nb.set(buf);nb.set(ch,buf.length);buf=nb;}else buf=ch;
   for(;;){
    if(buf.length<12)break;
    if(buf[0]!==0xAA||buf[1]!==0x55){buf=buf.subarray(1);continue;}
    var w=buf[2],h=buf[3],g=buf[4],need=12+w*h*(g?1:2);
    if(buf.length<need)break;
    drawFrame(buf.subarray(12,need),w,h,g);
    buf=buf.subarray(need);cnt++;
    if(cnt%4===0){var el=performance.now()-t0;fpsEl.textContent=(cnt*1000/el).toFixed(1)+' fps · '+w+'×'+h+(g?' 灰度':' 彩色');}
   }
   if(buf.length>260000)buf=new Uint8Array(0);
  }
 }catch(e){}
 if(camOn&&gen===camGen)setTimeout(function(){camLoop(gen);},400);
}
function camShow(){camOn=true;camGen++;document.getElementById('cam').classList.add('on');camLoop(camGen);}
function camHide(){camOn=false;camGen++;document.getElementById('cam').classList.remove('on');}
(function(){var bs=document.querySelectorAll('#cam .cm button');
for(var i=0;i<bs.length;i++){bs[i].onclick=function(){var m=this.getAttribute('data-m').split(',');camMode(+m[0],+m[1],+m[2]);};}})();
document.getElementById('vid').onclick=camShow;
document.getElementById('camx').onclick=camHide;
rd();setInterval(rd,2500);
</script></body></html>)rawliteral";

static void webRoot() {
    g_web.send_P(200, "text/html; charset=utf-8", QQ_PAGE);
}

static String jsonEsc(const String &s) {
    String o = s; o.replace("\\", "\\\\"); o.replace("\"", "\\\""); o.replace("\n", " "); o.replace("\r", " "); return o;
}

static void webApi() {
    String j = "[";
    for (int i = 0; i < g_qqInboxCount; i++) {
        if (i) j += ",";
        j += "{\"t\":\"" + jsonEsc(g_qqTs[i]) + "\",\"d\":" + (g_qqFromWeb[i] ? "1" : "0") + ",\"m\":\"" + jsonEsc(g_qqText[i]) + "\"}";
    }
    j += "]";
    g_web.send(200, "application/json", j);
}

static void webPost() {
    String msg = g_web.arg("msg");
    if (!msg.length()) msg = g_web.arg("plain");
    if (msg.length()) qqInboxAdd(msg, true);
    g_web.sendHeader("Location", "/");
    g_web.send(303, "text/plain", "ok");
}

// ---------- SD 上传：curl -F "file=@x.wav;filename=boot.wav" http://<ip>/upload ----------
// 先整份收进 PSRAM，END 时一次性写 SD：避免边收边写把 TCP 拖死/写坏
#define UP_MAX   (600 * 1024)
static uint8_t *g_upBuf = nullptr;
static size_t   g_upLen = 0;
static char     g_upName[64];

static void webUploadDone() {
    if (g_upBuf && g_upLen) {
        if (!g_card) g_card = mountCard();
        if (g_card) {
            if (!g_card->exists("/sounds")) g_card->mkdir("/sounds");
            String path = String("/sounds/") + g_upName;
            File f = g_card->open(path, FILE_WRITE);
            if (f) {
                size_t w = f.write(g_upBuf, g_upLen);
                f.close();
                dbg("[up] saved %s %u/%u\n", path.c_str(), (unsigned)w, (unsigned)g_upLen);
                g_web.send(200, "text/plain", String("ok ") + (unsigned)w);
            } else {
                dbg("[up] open fail\n");
                g_web.send(500, "text/plain", "open fail");
            }
        } else g_web.send(500, "text/plain", "no sd");
    } else g_web.send(500, "text/plain", "empty");
    if (g_upBuf) { free(g_upBuf); g_upBuf = nullptr; }
    g_upLen = 0;
}

static void webUploadStream() {
    HTTPUpload &up = g_web.upload();
    if (up.status == UPLOAD_FILE_START) {
        if (g_upBuf) { free(g_upBuf); g_upBuf = nullptr; }
        g_upBuf = (uint8_t *)ps_malloc(UP_MAX);
        g_upLen = 0;
        strncpy(g_upName, up.filename.c_str(), sizeof(g_upName) - 1);
        g_upName[sizeof(g_upName) - 1] = 0;
        dbg("[up] start %s buf=%d\n", g_upName, (int)(bool)g_upBuf);
    } else if (up.status == UPLOAD_FILE_WRITE) {
        if (g_upBuf && g_upLen + up.currentSize <= UP_MAX) {
            memcpy(g_upBuf + g_upLen, up.buf, up.currentSize);
            g_upLen += up.currentSize;
        }
    } else if (up.status == UPLOAD_FILE_END) {
        dbg("[up] recv %u bytes\n", (unsigned)g_upLen);
    }
}

// 原始 body 直传：curl --data-binary @boot.wav "http://<ip>/put?name=boot.wav"
// 紧循环读 socket + 直接写 SD，绕开 multipart 分块被 loop 速度卡住的问题
static void webPut() {
    String nm = g_web.arg("name");
    int len = g_web.clientContentLength();
    if (!nm.length() || len <= 0) { g_web.send(400, "text/plain", "bad"); return; }
    if (!g_card) g_card = mountCard();
    if (!g_card) { g_web.send(500, "text/plain", "no sd"); return; }
    if (!g_card->exists("/sounds")) g_card->mkdir("/sounds");
    String path = nm.startsWith("/") ? nm : (String("/sounds/") + nm);   // 带 / 的按整条路径写（如 /font/gb2312.fon）
    int slash = path.lastIndexOf('/');
    if (slash > 0) {
        String dir = path.substring(0, slash);
        if (dir.length() && !g_card->exists(dir)) g_card->mkdir(dir);
    }
    bool app = g_web.hasArg("app") && g_web.arg("app") == "1";   // app=1 追加写（分块上传用）
    File f = g_card->open(path, app ? FILE_APPEND : FILE_WRITE);
    if (!f) { g_web.send(500, "text/plain", "open fail"); return; }

    WiFiClient &cl = g_web.client();
    cl.setTimeout(3);
    cl.setTimeout(3);
    uint8_t buf[2048];
    int got = 0;
    uint32_t last = millis();
    while (got < len) {
        int want = (int)sizeof(buf);
        if (len - got < want) want = len - got;
        int n = cl.readBytes(buf, want);      // 阻塞读，超时才放弃（available() 轮询在大包上会漏）
        if (n <= 0) {
            if (millis() - last > 8000) break;
            continue;
        }
        f.write(buf, n);
        got += n;
        last = millis();
    }
    long fsz = f.size();
    f.close();
    dbg("[put] %s %d/%d size=%ld\n", path.c_str(), got, len, fsz);
    g_web.send(200, "text/plain", String("ok ") + got + "/" + len + " size=" + fsz);
}

// 反向：把 SD 上的文件取回 PC
//   curl -o a.wav "http://<ip>/get?name=/sounds/boot.wav"
static void webGet() {
    String nm = g_web.arg("name");
    if (!nm.length()) { g_web.send(400, "text/plain", "bad"); return; }
    if (!nm.startsWith("/")) nm = "/" + nm;
    if (!g_card) g_card = mountCard();
    if (!g_card || !g_card->exists(nm)) { g_web.send(404, "text/plain", "no file"); return; }
    File f = g_card->open(nm, FILE_READ);
    if (!f) { g_web.send(500, "text/plain", "open fail"); return; }
    uint32_t sz = (uint32_t)f.size();
    WiFiClient &cl = g_web.client();
    cl.setTimeout(5);
    // 直接手写响应头：走 WebServer 的 sendHeader/send 会叠出两个 Content-Type，
    // curl 判成 "Invalid Content-Length" 直接掐连接。
    cl.print("HTTP/1.1 200 OK\r\n");
    cl.print("Content-Type: application/octet-stream\r\n");
    cl.print("Content-Length: ");
    cl.print((unsigned)sz);
    cl.print("\r\nConnection: close\r\n\r\n");
    uint8_t buf[2048];
    uint32_t sent = 0;
    while (f.available()) {
        int n = f.read(buf, sizeof(buf));
        if (n <= 0) break;
        if (cl.write(buf, n) != (size_t)n) break;
        sent += n;
    }
    f.close();
    dbg("[get] %s %u/%u\n", nm.c_str(), (unsigned)sent, (unsigned)sz);
}

    // ---------- 网页版命令提示符：/sh 页面 + /cmd 执行 ----------
static const char SH_PAGE[] PROGMEM = R"rawliteral(<!doctype html><html><head><meta charset=utf-8>
<meta name=viewport content="width=device-width,initial-scale=1"><title>Chan CMD</title><style>
body{background:#0c0c0c;color:#c8d8c8;font:13px/1.5 Consolas,monospace;margin:0;padding:12px 12px 64px}
#o{white-space:pre-wrap;word-break:break-all}
#bar{display:flex;gap:8px;position:fixed;left:0;right:0;bottom:0;padding:10px;background:#111;border-top:1px solid #262626}
#bar span{color:#7ad07a}
#i{flex:1;background:#000;color:#d0ffd0;border:1px solid #333;padding:8px;font:13px Consolas,monospace;outline:none;min-width:0}
#b{background:#1a5f2a;color:#dfffe0;border:0;padding:0 16px;font:13px Consolas,monospace}
</style></head><body><div id=o>StackChan XP 命令提示符
输入 help 查看命令
</div>
<div id=bar><span>C:\&gt;</span><input id=i autocomplete=off autocapitalize=off spellcheck=false><button id=b>执行</button></div>
<script>
var o=document.getElementById('o'),i=document.getElementById('i');
function run(){var c=i.value.trim();if(!c)return;i.value='';
o.textContent+='C:\\> '+c+'\n';
fetch('/cmd?c='+encodeURIComponent(c)).then(function(r){return r.text();}).then(function(t){
if(t.length)o.textContent+=t+'\n';window.scrollTo(0,document.body.scrollHeight);});}
document.getElementById('b').onclick=run;
i.onkeydown=function(e){if(e.key==='Enter')run();};
i.focus();
</script></body></html>)rawliteral";

static void webSh()  { g_web.send_P(200, "text/html; charset=utf-8", SH_PAGE); }
static void webCmd() {
    String c = g_web.arg("c");
    String o = cmdExec(c);
    if (!c.length()) o = "usage: /cmd?c=help";
    g_web.send(200, "text/plain; charset=utf-8", o);
}


static void webCamStream();

static void webBegin() {
    g_web.on("/", HTTP_GET, webRoot);
    g_web.on("/sh", HTTP_GET, webSh);
    g_web.on("/cmd", HTTP_GET, webCmd);
    g_web.on("/api", HTTP_GET, webApi);
    g_web.on("/qq", HTTP_POST, webPost);
    g_web.on("/cam.rgb", HTTP_GET, webCam);
    g_web.on("/cam.stream", HTTP_GET, webCamStream);
    g_web.on("/head", HTTP_GET, webHead);
    g_web.on("/put", HTTP_POST, webPut);
    g_web.on("/get", HTTP_GET, webGet);
    g_web.on("/upload", HTTP_POST, webUploadDone, webUploadStream);
    g_web.begin();
    Serial.println("[web] inbox server on :80");
}

// ---------- CoreS3 摄像头（GC0308，官方引脚；帧缓冲 PSRAM） ----------
static bool     g_camOk = false;
static uint32_t g_lastCamMs = 0;
static uint32_t g_camFrames = 0;
static pixformat_t g_camFmt  = PIXFORMAT_RGB565;
static framesize_t g_camSize = FRAMESIZE_QQVGA;
static camera_config_t g_camCfg = {
    .pin_pwdn = -1, .pin_reset = -1, .pin_xclk = -1,
    .pin_sscb_sda = 12, .pin_sscb_scl = 11,
    .pin_d7 = 47, .pin_d6 = 48, .pin_d5 = 16, .pin_d4 = 15,
    .pin_d3 = 42, .pin_d2 = 41, .pin_d1 = 40, .pin_d0 = 39,
    .pin_vsync = 46, .pin_href = 38, .pin_pclk = 45,
    .xclk_freq_hz = 20000000,
    .ledc_timer = LEDC_TIMER_0, .ledc_channel = LEDC_CHANNEL_0,
    .pixel_format = PIXFORMAT_RGB565, .frame_size = FRAMESIZE_QQVGA,
    .jpeg_quality = 0, .fb_count = 2, .fb_location = CAMERA_FB_IN_PSRAM,
    .grab_mode = CAMERA_GRAB_LATEST, .sccb_i2c_port = -1,
};
static bool cameraInit() {
    if (g_camOk) return true;
    M5.In_I2C.release();          // 让出内部 I2C 给摄像头 SCCB
    esp_err_t err = esp_camera_init(&g_camCfg);
    if (err != ESP_OK) { dbg("[cam] init fail %d\n", (int)err); return false; }
    // 暗光下 AGC 会把曝光拉到几十毫秒，实际帧率掉到个位数——抬高增益上限换取曝光时间
    sensor_t *s = esp_camera_sensor_get();
    if (s) { s->set_gainceiling(s, GAINCEILING_8X); s->set_ae_level(s, 1); }
    g_camOk = true;
    dbg("[cam] init ok\n");
    return true;
}
static void cameraTick() {
    if (!g_camOk || millis() - g_lastCamMs < 100) return;
    g_lastCamMs = millis();
    if (!cameraEnsure(PIXFORMAT_RGB565, FRAMESIZE_QQVGA)) return;   // 网页拿走过 JPEG 模式就切回来
    camera_fb_t *fb = esp_camera_fb_get();
    if (!fb) return;
    int cx = (M5.Display.width() - fb->width) / 2;
    M5.Display.pushImage(cx, 59, fb->width, fb->height, (uint16_t *)fb->buf);
    esp_camera_fb_return(fb);
    g_camFrames++;
}

// 本地预览要 RGB565/QQVGA，网页要 JPEG/QVGA，同一颗 sensor 只能二选一，按需切
static bool cameraEnsure(pixformat_t fmt, framesize_t size) {
    if (!g_camOk) return false;
    if (g_camFmt == fmt && g_camSize == size) return true;
    sensor_t *s = esp_camera_sensor_get();
    if (!s) return false;
    if (size != g_camSize) { if (s->set_framesize(s, size) != 0) return false; g_camSize = size; }
    if (fmt  != g_camFmt)  { if (s->set_pixformat(s, fmt)   != 0) return false; g_camFmt  = fmt;  }
    for (int i = 0; i < 3; i++) { camera_fb_t *t = esp_camera_fb_get(); if (t) esp_camera_fb_return(t); }
    dbg("[cam] fmt=%d size=%d\n", (int)fmt, (int)size);
    return true;
}

// 网页端取一帧原始 RGB565（GC0308 不支持 JPEG，板上也不做编码，交给浏览器解）
// 本地视频通话占用时让路，避免两边抢同一路 DVP 数据
static void webCam() {
    if (g_activeApp == APP_QQ && g_qqStage == 2) { g_web.send(409, "text/plain", "local preview"); return; }
    bool wasOk = g_camOk;
    if (!cameraInit() || !cameraEnsure(PIXFORMAT_RGB565, FRAMESIZE_QQVGA)) {
        g_web.send(503, "text/plain", "cam fail"); return;
    }
    if (!wasOk) {                       // 刚初始化，前几帧是黑的，先丢掉
        for (int i = 0; i < 3; i++) { camera_fb_t *t = esp_camera_fb_get(); if (t) esp_camera_fb_return(t); }
    }
    camera_fb_t *fb = esp_camera_fb_get();
    if (!fb) { g_web.send(503, "text/plain", "fb fail"); return; }
    WiFiClient &cl = g_web.client();
    cl.print("HTTP/1.1 200 OK\r\nContent-Type: application/octet-stream\r\nContent-Length: ");
    cl.print((unsigned)fb->len);
    cl.print("\r\nX-W: "); cl.print((int)fb->width);
    cl.print("\r\nX-H: "); cl.print((int)fb->height);
    cl.print("\r\nCache-Control: no-store, max-age=0\r\nAccess-Control-Allow-Origin: *\r\nConnection: close\r\n\r\n");
    cl.write(fb->buf, fb->len);
    esp_camera_fb_return(fb);
    cl.flush();
    cl.stop();
    g_camFrames++;
}

// 网页端连续取帧：一条 TCP 里一直吐帧（chunked），省掉每帧一次 TCP 握手。
// 帧格式（先 12 字节头，再像素）：
//   AA 55 | w | h | gray | 0 | seqL seqH | ms(4, LE) | pixels
// 带头的目的：浏览器能自己算 fps、按 w/h 自适应解像素，不用猜尺寸。
// 尺寸/格式由查询参数决定：/cam.stream?w=160&h=120&gray=1
#define CAM_OUT_W 160
#define CAM_OUT_H 120
#define CAM_MAX_W 320
#define CAM_MAX_H 240
#define CAM_HDR   12
#define CAM_PFX   7        // chunk 前缀 "xxxxx\r\n" 固定 7 字节
static uint8_t *g_camOut = nullptr;
static size_t   g_camCap = 0;

static void webCamStream() {
    if (g_activeApp == APP_QQ && g_qqStage == 2) { g_web.send(409, "text/plain", "local preview"); return; }
    if (!cameraInit() || !cameraEnsure(PIXFORMAT_RGB565, FRAMESIZE_QQVGA)) {
        g_web.send(503, "text/plain", "cam fail"); return;
    }
    int ow = g_web.arg("w").toInt(), oh = g_web.arg("h").toInt();
    bool gray = g_web.arg("gray") == "1";
    if (ow < 64 || ow > CAM_MAX_W) ow = CAM_OUT_W;
    if (oh < 48 || oh > CAM_MAX_H) oh = CAM_OUT_H;
    size_t payload = (size_t)ow * oh * (gray ? 1 : 2);
    size_t need = CAM_PFX + CAM_HDR + payload + 2;  // chunk 前缀 + 帧头 + 像素 + CRLF
    if (need > g_camCap) {                          // 换尺寸时重分配一次
        free(g_camOut); g_camOut = (uint8_t *)malloc(need);
        g_camCap = g_camOut ? need : 0;
    }
    if (!g_camOut) { g_web.send(503, "text/plain", "mem"); return; }
    dbg("[cam] stream %dx%d gray=%d\n", ow, oh, (int)gray);

    WiFiClient &cl = g_web.client();
    cl.setNoDelay(true);
    cl.print("HTTP/1.1 200 OK\r\nContent-Type: application/octet-stream\r\n"
             "Transfer-Encoding: chunked\r\nCache-Control: no-store\r\n"
             "Access-Control-Allow-Origin: *\r\n\r\n");
    uint16_t seq = 0;
    uint32_t t0 = millis();
    while (cl.connected() && millis() - t0 < 120000) {
        if (g_activeApp == APP_QQ && g_qqStage == 2) break;   // 本地预览要摄像头，让路
        camera_fb_t *fb = esp_camera_fb_get();
        if (!fb) { delay(5); continue; }
        uint8_t *base = g_camOut + CAM_PFX;            // 前面 CAM_PFX 字节留给 chunk 前缀
        uint8_t *pix  = base + CAM_HDR;
        int sw = fb->width, sh = fb->height;
        const uint8_t *src = fb->buf;
        if (gray) {
            // 4:2:0 式的直接抽样转灰度：字节量砍一半，暗光下最容易看出差别
            for (int oy = 0; oy < oh; oy++) {
                const uint8_t *row = src + (size_t)(oy * sh / oh) * sw * 2;
                uint8_t *dst = pix + (size_t)oy * ow;
                for (int ox = 0; ox < ow; ox++) {
                    const uint8_t *sp = row + (size_t)(ox * sw / ow) * 2;
                    uint16_t v = (uint16_t)((sp[0] << 8) | sp[1]);      // 高字节在前
                    dst[ox] = (uint8_t)(((v >> 11 & 31) * 77 + (v >> 5 & 63) * 150 + (v & 31) * 29) >> 8);
                }
            }
        } else {
            for (int oy = 0; oy < oh; oy++) {
                const uint8_t *row = src + (size_t)(oy * sh / oh) * sw * 2;
                uint8_t *dst = pix + (size_t)oy * ow * 2;
                for (int ox = 0; ox < ow; ox++) {
                    const uint8_t *sp = row + (size_t)(ox * sw / ow) * 2;
                    dst[ox * 2] = sp[0]; dst[ox * 2 + 1] = sp[1];
                }
            }
        }
        uint32_t ms = millis();
        base[0] = 0xAA; base[1] = 0x55;
        base[2] = (uint8_t)ow; base[3] = (uint8_t)oh; base[4] = gray ? 1 : 0; base[5] = 0;
        base[6] = (uint8_t)(seq & 0xFF); base[7] = (uint8_t)(seq >> 8);
        base[8] = (uint8_t)(ms & 0xFF);       base[9]  = (uint8_t)((ms >> 8) & 0xFF);
        base[10] = (uint8_t)((ms >> 16) & 0xFF); base[11] = (uint8_t)((ms >> 24) & 0xFF);
        size_t total = CAM_HDR + payload;
        int hn = snprintf((char *)g_camOut, CAM_PFX + 1, "%05x\r\n", (unsigned)total);  // 固定 7 字节
        if (hn != CAM_PFX) {                            // 万一超 0xFFFFF，退回两段写
            cl.write((const uint8_t *)g_camOut, hn);
            cl.write(base, total);
        } else {
            (base + total)[0] = '\r';
            (base + total)[1] = '\n';
            cl.write(g_camOut, CAM_PFX + total + 2);    // 前缀+帧头+像素+CRLF 一次写出
        }
        esp_camera_fb_return(fb);
        seq++; g_camFrames++;
        if (!cl.connected()) break;
    }
    cl.print("0\r\n\r\n");
    cl.flush();
    cl.stop();
    dbg("[cam] stream end frames=%u\n", (unsigned)g_camFrames);
}

static void probeSD() {
    g_card = mountCard();
    if (!g_card) { Serial.println("[sd] mount FAIL / no card"); return; }
    File root = g_card->open("/");
    if (!root) { Serial.println("[sd] open / FAIL"); return; }
    int n = 0;
    File f = root.openNextFile();
    while (f && n < 40) {
        Serial.printf("[sd] %s  size=%d  dir=%d\n", f.name(), (int)f.size(), f.isDirectory() ? 1 : 0);
        f.close();
        f = root.openNextFile();
        n++;
    }
    root.close();
    Serial.printf("[sd] entries=%d mounted=YES\n", n);
}

static void probeMP3() {
    if (!g_card) g_card = mountCard();
    if (!g_card) { Serial.println("[sd] mount FAIL"); return; }
    File d = g_card->open("/mp3");
    if (!d) { Serial.println("[mp3] open /mp3 FAIL"); return; }
    int n = 0;
    File f = d.openNextFile();
    while (f && n < 40) {
        Serial.printf("[mp3] %s  size=%d  dir=%d\n", f.name(), (int)f.size(), f.isDirectory() ? 1 : 0);
        f.close();
        f = d.openNextFile();
        n++;
    }
    d.close();
    Serial.printf("[mp3] entries=%d @ /mp3\n", n);
}

// ---------- 文件管理器导航 ----------
static String joinPath(const String &dir, const String &name) {
    if (dir == "/") return "/" + name;
    return dir + "/" + name;
}
static String parentPath(const String &dir) {
    if (dir == "/") return "/";
    int slash = dir.lastIndexOf('/');
    if (slash <= 0) return "/";
    return dir.substring(0, slash);
}

static void scanDir(const String &path) {
    g_fileCount = 0;
    g_fileSel = 0;
    if (!g_card) return;
    File dir = g_card->open(path);
    if (!dir) { setStatus("cannot open dir"); return; }
    if (path != "/") {
        g_fileName[g_fileCount] = "..";
        g_fileDir[g_fileCount] = true;
        g_fileCount++;
    }
    File f = dir.openNextFile();
    while (f && g_fileCount < MAX_FILES) {
        String name = f.name();
        int slash = name.lastIndexOf('/');
        if (slash >= 0) name = name.substring(slash + 1);
        if (name.length()) {
            g_fileName[g_fileCount] = name;
            g_fileDir[g_fileCount] = f.isDirectory();
            g_fileCount++;
        }
        f.close();
        f = dir.openNextFile();
    }
    dir.close();
}

static void openFiles() {
    if (!g_card) g_card = mountCard();
    if (g_openMask & appBit(APP_FILES)) { scanDir(g_curDir); appActivate(APP_FILES); return; }
    g_curDir = "/";
    scanDir(g_curDir);
    appActivate(APP_FILES);
}

static void filesMove(int dir) {
    if (g_fileCount == 0) return;
    g_fileSel += dir;
    if (g_fileSel < 0) g_fileSel = g_fileCount - 1;
    if (g_fileSel >= g_fileCount) g_fileSel = 0;
    g_dirty = true;
}

static void filesEnter() {
    if (g_fileSel < 0 || g_fileSel >= g_fileCount) return;
    if (g_fileName[g_fileSel] == "..") {
        g_curDir = parentPath(g_curDir);
    } else if (g_fileDir[g_fileSel]) {
        g_curDir = joinPath(g_curDir, g_fileName[g_fileSel]);
    } else {
        setStatus("file open: not supported yet");
        return;
    }
    scanDir(g_curDir);
    g_dirty = true;
}

// ---------- 回收站（删除到 /trash，manifest 记原路径，可还原） ----------
static void ensureTrashDir() {
    if (!g_card) g_card = mountCard();
    if (g_card && !g_card->exists(TRASH_DIR)) g_card->mkdir(TRASH_DIR);
}

// 读 manifest 填充回收站列表（每行：trashName|origFullPath）
static void scanTrash() {
    g_trashCount = 0;
    g_trashSel = 0;
    if (!g_card) return;
    File mf = g_card->open(TRASH_MANIFEST, "r");
    if (!mf) return;
    while (mf.available() && g_trashCount < MAX_TRASH) {
        String line = mf.readStringUntil('\n');
        line.trim();
        if (!line.length()) continue;
        int sep = line.indexOf('|');
        if (sep <= 0) continue;
        g_trashName[g_trashCount] = line.substring(0, sep);
        g_trashOrig[g_trashCount] = line.substring(sep + 1);
        g_trashCount++;
    }
    mf.close();
}

// 用当前列表重写 manifest
static void writeTrashManifest() {
    if (!g_card) return;
    g_card->remove(TRASH_MANIFEST);
    File mf = g_card->open(TRASH_MANIFEST, "w");
    if (!mf) return;
    for (int i = 0; i < g_trashCount; i++)
        mf.println(g_trashName[i] + "|" + g_trashOrig[i]);
    mf.close();
}

// 文件管理器：删除选中文件到回收站（仅文件，不含目录/..）
static void filesDelete() {
    if (g_fileSel < 0 || g_fileSel >= g_fileCount) return;
    if (g_fileName[g_fileSel] == ".." || g_fileDir[g_fileSel]) {
        setStatus("只能删除文件"); return;
    }
    ensureTrashDir();
    if (!g_card) { setStatus("no card"); return; }
    String orig = joinPath(g_curDir, g_fileName[g_fileSel]);
    String tname = String(millis()) + "_" + g_fileName[g_fileSel];
    String tpath = String(TRASH_DIR) + "/" + tname;
    if (!g_card->rename(orig.c_str(), tpath.c_str())) {
        setStatus("删除失败"); return;
    }
    File mf = g_card->open(TRASH_MANIFEST, "a");
    if (mf) { mf.println(tname + "|" + orig); mf.close(); }
    setStatus("已删除到回收站");
    scanDir(g_curDir);
    g_dirty = true;
}

static void openTrash() {
    ensureTrashDir();
    scanTrash();
    appActivate(APP_TRASH);
}

static void trashMove(int dir) {
    if (g_trashCount == 0) return;
    g_trashSel += dir;
    if (g_trashSel < 0) g_trashSel = g_trashCount - 1;
    if (g_trashSel >= g_trashCount) g_trashSel = 0;
    g_dirty = true;
}

static void trashRestore() {
    if (g_trashSel < 0 || g_trashSel >= g_trashCount) return;
    String tpath = String(TRASH_DIR) + "/" + g_trashName[g_trashSel];
    String orig = g_trashOrig[g_trashSel];
    // 确保原目录存在
    String pdir = parentPath(orig);
    if (pdir != "/" && !g_card->exists(pdir.c_str())) g_card->mkdir(pdir.c_str());
    if (g_card->exists(orig.c_str())) { setStatus("原位置已有同名文件"); return; }
    if (!g_card->rename(tpath.c_str(), orig.c_str())) { setStatus("还原失败"); return; }
    // 从列表移除并重写 manifest
    for (int i = g_trashSel; i < g_trashCount - 1; i++) {
        g_trashName[i] = g_trashName[i + 1];
        g_trashOrig[i] = g_trashOrig[i + 1];
    }
    g_trashCount--;
    writeTrashManifest();
    if (g_trashSel >= g_trashCount) g_trashSel = g_trashCount - 1;
    if (g_trashSel < 0) g_trashSel = 0;
    setStatus("已还原");
    g_dirty = true;
}

static void trashDeletePerm() {
    if (g_trashSel < 0 || g_trashSel >= g_trashCount) return;
    String tpath = String(TRASH_DIR) + "/" + g_trashName[g_trashSel];
    g_card->remove(tpath.c_str());
    for (int i = g_trashSel; i < g_trashCount - 1; i++) {
        g_trashName[i] = g_trashName[i + 1];
        g_trashOrig[i] = g_trashOrig[i + 1];
    }
    g_trashCount--;
    writeTrashManifest();
    if (g_trashSel >= g_trashCount) g_trashSel = g_trashCount - 1;
    if (g_trashSel < 0) g_trashSel = 0;
    setStatus("已彻底删除");
    g_dirty = true;
}

// ---------- 网络连接（模拟拨号 + NTP 对时） ----------
static void applyNtpTime() {
    struct tm ti;
    if (getLocalTime(&ti, 5000)) {
        g_baseClockSec = (uint32_t)((ti.tm_hour * 3600 + ti.tm_min * 60 + ti.tm_sec) % 86400);
        Serial.printf("[ntp] ok %02d:%02d:%02d\n", ti.tm_hour, ti.tm_min, ti.tm_sec);
    } else {
        Serial.println("[ntp] getLocalTime timeout");
    }
}

static void startDial() {
    g_netState = NET_DIALING;
    g_netMsg = "Dialing...";
    g_netDialStart = millis();
    g_netLostMs = 0;
    WiFi.begin(g_netUser.c_str(), g_netPass.c_str());
    g_dirty = true;
}

// 拨号配置持久化：/net.conf  (ssid / pass / auto)
// 容错：Windows 记事本存的 UTF-8 BOM、CRLF、值两边带引号，都吃掉——否则键名对不上就静默用默认值
static void loadNetConf() {
    if (!g_card) g_card = mountCard();
    if (!g_card) return;
    File f = g_card->open(NET_CONF, FILE_READ);
    if (!f) return;
    bool first = true;
    while (f.available()) {
        String line = f.readStringUntil('\n');
        line.replace("\r", "");
        if (first && line.length() >= 3 && (uint8_t)line[0] == 0xEF &&
            (uint8_t)line[1] == 0xBB && (uint8_t)line[2] == 0xBF) line.remove(0, 3);   // UTF-8 BOM
        first = false;
        line.trim();
        if (line.startsWith("#") || line.startsWith(";")) continue;
        int eq = line.indexOf('=');
        if (eq <= 0) continue;
        String k = line.substring(0, eq), v = line.substring(eq + 1);
        k.trim(); v.trim();
        if (v.length() >= 2 && (v[0] == '"' || v[0] == '\'')) {         // "ssid"="xx"
            v.remove(0, 1);
            if (v.length() && (v[v.length() - 1] == '"' || v[v.length() - 1] == '\''))
                v.remove(v.length() - 1);
        }
        if (k == "ssid" && v.length()) g_netUser = v;
        else if (k == "pass") g_netPass = v;
        else if (k == "ssid2" && v.length()) g_profSsid[1] = v;
        else if (k == "pass2") g_profPass[1] = v;
        else if (k == "ssid3" && v.length()) g_profSsid[2] = v;
        else if (k == "pass3") g_profPass[2] = v;
        else if (k == "auto") g_netAuto = (v != "0");
    }
    f.close();
    g_profSsid[0] = g_netUser;
    g_profPass[0] = g_netPass;
    g_profN = 1;
    for (int i = 1; i < 3; i++) if (g_profSsid[i].length()) g_profN = i + 1;
    g_netSavedUser = g_netUser;
    g_netSavedPass = g_netPass;
    dbg("[net] conf ssid=%s pass=%u chars auto=%d profiles=%u\n", g_netUser.c_str(),
        (unsigned)g_netPass.length(), (int)g_netAuto, (unsigned)g_profN);
    for (int i = 0; i < g_profN; i++) dbg("[net] prof%d %s\n", i, g_profSsid[i].c_str());
}

static void saveNetConf() {
    if (!g_card) g_card = mountCard();
    if (!g_card) return;
    g_profSsid[0] = g_netUser;                 // 界面里改的那一套永远是第 1 套
    g_profPass[0] = g_netPass;
    File f = g_card->open(NET_CONF, FILE_WRITE);
    if (!f) return;
    f.printf("ssid=%s\npass=%s\nauto=%d\n", g_netUser.c_str(), g_netPass.c_str(),
             g_netAuto ? 1 : 0);
    for (int i = 1; i < 3; i++)
        if (g_profSsid[i].length())
            f.printf("ssid%d=%s\npass%d=%s\n", i + 1, g_profSsid[i].c_str(), i + 1, g_profPass[i].c_str());
    f.close();
    dbg("[net] conf saved\n");
}

// 当前这套 SSID 不在附近时，看看另外几套里有没有能用的
static bool switchToProfileSeenInScan() {
    for (int i = 0; i < g_profN; i++) {
        if (g_profSsid[i] == g_netUser) continue;
        for (int k = 0; k < g_apCount; k++)
            if (g_apSsid[k] == g_profSsid[i]) {
                g_netUser = g_profSsid[i];
                g_netPass = g_profPass[i];
                dbg("[net] switch to profile %d (%s)\n", i, g_netUser.c_str());
                return true;
            }
    }
    return false;
}

// ---------- 附近 WiFi 扫描（网络连接窗口里可直接挑） ----------
// 扫描只扫 2.4G：家里的 5G 同名网络根本不会出现在列表里，这本身就是一条诊断信息。

static const char *wifiWhy(int st) {
    switch (st) {
        case WL_NO_SSID_AVAIL:   return "找不到这个SSID:只支持2.4G,5G看不到";
        case WL_CONNECT_FAILED:  return "连接被拒:多半密码不对";
        case WL_CONNECTION_LOST: return "连上又掉了:信号弱或路由踢人";
        case WL_DISCONNECTED:    return "未连接";
        case WL_IDLE_STATUS:     return "网卡空闲";
        case WL_SCAN_COMPLETED:  return "扫描完成";
        default:                 return "连接失败";
    }
}

static void netScan() {
    g_apCount = 0; g_apSel = 0;
    struct { String s; int32_t r; } tmp[24];
    int m = 0;
    int n = WiFi.scanNetworks(false, true);       // 同步扫描，约 1~2 秒（含隐藏 SSID）
    if (n < 0) {                                  // 正在重连时扫描会被拒，断开一次再扫
        Serial.printf("[net] scan rejected n=%d, retry after disconnect\n", n);
        WiFi.disconnect(false, false);
        delay(300);
        n = WiFi.scanNetworks(false, true);
    }
    for (int i = 0; i < n && m < 24; i++) {
        String s = WiFi.SSID(i);
        if (!s.length()) s = "(隐藏 " + WiFi.BSSIDstr(i) + ")";   // 隐藏 SSID 也列出来，便于判断是不是路由器藏了名字
        int32_t r = WiFi.RSSI(i);
        bool dup = false;
        for (int k = 0; k < m; k++) if (tmp[k].s == s) { dup = true; if (r > tmp[k].r) tmp[k].r = r; break; }
        if (!dup) { tmp[m].s = s; tmp[m].r = r; m++; }
    }
    for (int i = 0; i < m; i++)                   // 按信号从强到弱
        for (int k = i + 1; k < m; k++) if (tmp[k].r > tmp[i].r) { auto t = tmp[i]; tmp[i] = tmp[k]; tmp[k] = t; }
    for (int i = 0; i < m && i < NET_AP_MAX; i++) { g_apSsid[i] = tmp[i].s; g_apRssi[i] = tmp[i].r; g_apCount++; }
    // 记录每个 AP，必须在 scanDelete() 之前读完（删完再查 SSID/RSSI 全是空的）
    bool hit = false;
    for (int i = 0; i < n; i++) {
        String ss = WiFi.SSID(i);
        Serial.printf("[net] seen%d %s  %d dBm ch=%d enc=%d\n", i, ss.length() ? ss.c_str() : "(hidden)",
                      (int)WiFi.RSSI(i), WiFi.channel(i), (int)WiFi.encryptionType(i));
        if (ss == g_netUser) {
            Serial.printf("[net] match \"%s\" rssi=%d ch=%d enc=%d\n",
                          g_netUser.c_str(), (int)WiFi.RSSI(i), WiFi.channel(i), (int)WiFi.encryptionType(i));
            hit = true;
        }
    }
    WiFi.scanDelete();
    dbg("[net] scan %d ap, keep %u\n", n, (unsigned)g_apCount);
    if (!hit) Serial.printf("[net] \"%s\" NOT in 2.4G scan (%d ap seen)\n", g_netUser.c_str(), n);
}

// 连上后统一做的事（手动拨号与自动重连共用，只做一次）
static void netOnUp() {
    g_netState = NET_ONLINE;
    g_netMsg = "Connected " + WiFi.localIP().toString();
    g_netUpSince = millis();
    g_netLostMs = 0;
    g_netRetry = 0;
    dbg("[net] online ip=%s\n", WiFi.localIP().toString().c_str());
    MDNS.begin("chan");
    configTime(8 * 3600, 0, "ntp.aliyun.com", "pool.ntp.org");
    applyNtpTime();
    if (g_netUser != g_netSavedUser || g_netPass != g_netSavedPass) {   // 改过的凭据落盘
        saveNetConf();
        g_netSavedUser = g_netUser;
        g_netSavedPass = g_netPass;
    }
    setStatus("网络已连接");
    g_dirty = true;
}

static void openNetwork() {
    if (g_openMask & appBit(APP_NETWORK)) { appActivate(APP_NETWORK); return; }
    g_netField = 0;
    appActivate(APP_NETWORK);
    if (WiFi.status() != WL_CONNECTED) netScan();   // 没联网就直接把附近能连的列出来
}

static String &netFieldRef() { return g_netField == 0 ? g_netUser : g_netPass; }

static void pollNet() {
    uint32_t now = millis();

    if (g_netState == NET_DIALING) {
        if (WiFi.status() == WL_CONNECTED) {
            netOnUp();
        } else if (now - g_netDialStart > 15000) {
            g_netState = g_netAuto ? NET_RECONN : NET_FAIL;
            g_netMsg = String(wifiWhy(WiFi.status()));
            g_netRetryMs = now;
            dbg("[net] dial failed status=%d (%s) ssid=%s\n", (int)WiFi.status(),
                wifiWhy(WiFi.status()), g_netUser.c_str());
            int st = WiFi.status();
            if ((st == WL_NO_SSID_AVAIL || st == WL_DISCONNECTED) && now - g_netScanMs > 60000UL) {
                g_netScanMs = now;                      // 名字/频段/位置变了：扫一遍，能换配置就换
                netScan();
                if (switchToProfileSeenInScan()) { startDial(); return; }
            }
            g_dirty = true;
        }
        return;
    }

    if (g_netState == NET_ONLINE) {
        if (WiFi.status() != WL_CONNECTED) {
            if (!g_netLostMs) g_netLostMs = now;
            else if (now - g_netLostMs > 4000) {          // 4s 判定真的掉线，躲过瞬断
                g_netState = NET_RECONN;
                g_netRetry = 0;
                g_netRetryMs = now;
                g_netMsg = "Link lost, reconnecting";
                dbg("[net] link lost\n");
                setStatus("网络断开，重连中");
                g_dirty = true;
            }
        } else {
            g_netLostMs = 0;
            if (now - g_netUpSince > 6UL * 3600UL * 1000UL) {   // 6 小时重对时，压晶振漂移
                configTime(8 * 3600, 0, "ntp.aliyun.com", "pool.ntp.org");
                applyNtpTime();
                g_netUpSince = now;
            }
        }
        return;
    }

    if (g_netState == NET_RECONN) {      // 指数退避：2/4/8/16/30s 封顶
        uint32_t wait = 2000UL << (g_netRetry > 3 ? 3 : g_netRetry);
        if (wait > 30000UL) wait = 30000UL;
        if (now - g_netRetryMs >= wait) {
            g_netRetry++;
            g_netMsg = "Reconnecting #" + String(g_netRetry);
            g_netDialStart = now;
            g_netRetryMs = now;
            g_netState = NET_DIALING;
            WiFi.disconnect(false, false);
            WiFi.begin(g_netUser.c_str(), g_netPass.c_str());
            dbg("[net] retry %d\n", (int)g_netRetry);
            g_dirty = true;
        }
    }
}

// ---------- 音乐播放器 ----------
static String baseName(const String &path) {
    int s = path.lastIndexOf('/');
    return s >= 0 ? path.substring(s + 1) : path;
}

static void scanMp3() {
    g_mp3Count = 0;
    if (!g_card) g_card = mountCard();
    if (!g_card) return;
    File d = g_card->open("/mp3");
    if (!d) return;
    File f = d.openNextFile();
    while (f && g_mp3Count < MAX_MP3) {
        String name = f.name();
        bool isDir = f.isDirectory();
        f.close();
        String lower = name; lower.toLowerCase();
        if (!isDir && (lower.endsWith(".mp3") || lower.endsWith(".wav"))) {
            String full = name.startsWith("/") ? name : String("/mp3/") + name;
            g_mp3List[g_mp3Count++] = full;
        }
        f = d.openNextFile();
    }
    d.close();
    for (int i = 0; i < g_mp3Count - 1; i++)
        for (int j = i + 1; j < g_mp3Count; j++)
            if (g_mp3List[j] < g_mp3List[i]) {
                String t = g_mp3List[i]; g_mp3List[i] = g_mp3List[j]; g_mp3List[j] = t;
            }
}

static void audioLock()   { if (g_audioMux) xSemaphoreTakeRecursive(g_audioMux, portMAX_DELAY); }
static void audioUnlock() { if (g_audioMux) xSemaphoreGiveRecursive(g_audioMux); }

static void audioStop() {
    audioLock();
    if (g_gen) { g_gen->stop(); g_gen = nullptr; }
    if (g_out) g_out->stop();
    if (g_mp3Id3) { g_mp3Id3->RegisterMetadataCB(nullptr, nullptr); g_mp3Id3->close(); delete g_mp3Id3; g_mp3Id3 = nullptr; }
    if (g_mp3File) g_mp3File->close();
    g_mp3Playing = false;
    g_paused = false;
    g_pauseDrainUntil = 0;
    M5.Speaker.setVolume(spkVol());   // 暂停时被压到 0 的话，这里必须还回来
    audioUnlock();
}

static bool audioPlay(int idx) {
    if (idx < 0 || idx >= g_mp3Count) return false;
    audioLock();
    audioStop();
    g_mp3Index = idx;
    if (!g_mp3File) g_mp3File = new AudioFileSourceFS(*g_card);
    String full = g_mp3List[idx];
    bool ok = g_mp3File->open(full.c_str());
    if (ok) {
        String lower = full; lower.toLowerCase();
        if (lower.endsWith(".wav")) {
            g_gen = &g_wavGen;
            ok = g_gen->begin(g_mp3File, g_out);
        } else {
            g_mp3Id3 = new AudioFileSourceID3(g_mp3File);
            g_mp3Id3->open(full.c_str());
            g_gen = &g_mp3Gen;
            ok = g_gen->begin(g_mp3Id3, g_out);
        }
    }
    if (!ok) { audioStop(); audioUnlock(); return false; }
    g_mp3Playing = true;
    g_paused = false;
    g_playStartMs = millis();
    g_pauseAccumMs = 0;
    g_dirty = true;
    g_musicPartial = false;   // 切歌需整窗刷新歌名/列表
    dbg("[mp3] play %s\n", full.c_str());
    audioUnlock();
    return true;
}

static void audioNext(int step) {
    int n = g_mp3Count;
    if (n == 0) return;
    for (int t = 0; t < n; t++) {
        int idx = ((g_mp3Index + step) % n + n) % n;
        if (audioPlay(idx)) return;
        step = 1;
    }
}

static void audioTogglePause() {
    if (!g_mp3Playing) return;
    audioLock();
    if (!g_paused) {
        g_paused = true;
        g_pauseStartMs = millis();
        g_pauseDrainUntil = millis() + 90;   // 继续解码 90ms：把 3 个已排队缓冲静音放完
        M5.Speaker.setVolume(0);             // 立刻静音，避免尾音拖尾/爆音
    } else {
        g_paused = false;
        g_pauseAccumMs += millis() - g_pauseStartMs;
        M5.Speaker.setVolume(spkVol());      // 音量恢复，解码数据是连续的，无断点
    }
    audioUnlock();
    g_dirty = true;
}

// 人耳听感近似对数：界面 0..255 做平方映射后给扬声器，低音量段调节更细腻
static uint8_t spkVol() { return (uint8_t)((uint32_t)g_volume * (uint32_t)g_volume / 255); }

static void audioVolume(int delta) {
    g_volume += delta;
    if (g_volume < 0) g_volume = 0;
    if (g_volume > 255) g_volume = 255;
    M5.Speaker.setVolume(spkVol());
    g_dirty = true;
}

// 已播放秒数（扣除暂停）
static uint32_t audioElapsedSec() {
    if (!g_mp3Playing) return 0;
    uint32_t paused = g_pauseAccumMs + (g_paused ? (millis() - g_pauseStartMs) : 0);
    return (millis() - g_playStartMs - paused) / 1000;
}

static void decodeTask(void *) {
    for (;;) {
        audioLock();
        int req = g_trackReq.exchange(0);
        if (req) audioNext(req);
        if (g_gen && g_gen->isRunning() &&
            (!g_paused || (int32_t)(g_pauseDrainUntil - millis()) > 0)) {
            if (!g_gen->loop()) audioNext(1);
        }
        audioUnlock();
        vTaskDelay(1);   // 让出 CPU，避免饿死同核任务
    }
}

static void ensureAudio() {
    if (!g_out) {
        g_audioMux = xSemaphoreCreateRecursiveMutex();
        M5.Speaker.begin();
        M5.Speaker.setVolume(spkVol());
        g_out = new AudioOutputM5Speaker(&M5.Speaker, 0);
        g_out->setup();
        // 解码放 core0（BLE/WiFi 核），UI 主循环在 core1 不被饿死
        xTaskCreatePinnedToCore(decodeTask, "decodeTask", 4096, nullptr, 2, &g_decodeTask, 0);
    }
}

static void openMusic() {
    ensureAudio();
    if (g_mp3Count == 0) scanMp3();
    appActivate(APP_MUSIC);
}

// ---------- 绘制 ----------
// 表按码点升序（gen_font.py 保证），二分查找：500+ 字下比线性扫快一个量级
// ---------- SD 全字库（可选）：/font/gb2312.fon ----------
// 内置字库只收源码里出现过的字；SD 上放整张 GB2312（6763 字）就能显示任意中文文件名/歌名。
// 文件格式：'CNF1' + u32 count + count 条 {u16 cp; u8 bmp[32]}，按码点升序，点阵规格同内置。
#pragma pack(push, 1)
struct SdGlyph { uint16_t cp; uint8_t bmp[32]; };
#pragma pack(pop)
static uint8_t  *g_sdFont = nullptr;
static uint32_t  g_sdFontCount = 0;
static CnGlyph   g_glyphTmp;              // SD 命中时借出去的那一个

static void loadSdFont() {
    if (g_sdFont || !g_card) return;
    File f = g_card->open("/font/gb2312.fon", FILE_READ);
    if (!f) { dbg("[font] no /font/gb2312.fon, builtin only (%u)\n", (unsigned)FONT_CN_COUNT); return; }
    uint8_t hdr[8];
    if (f.read(hdr, 8) != 8 || memcmp(hdr, "CNF1", 4) != 0) {
        f.close(); dbg("[font] bad magic, ignore\n"); return;
    }
    uint32_t n = (uint32_t)hdr[4] | ((uint32_t)hdr[5] << 8) | ((uint32_t)hdr[6] << 16) | ((uint32_t)hdr[7] << 24);
    if (n == 0 || n > 12000) { f.close(); dbg("[font] bad count %u\n", (unsigned)n); return; }
    size_t bytes = (size_t)n * sizeof(SdGlyph);
    uint8_t *p = (uint8_t *)heap_caps_malloc(bytes, MALLOC_CAP_SPIRAM);
    if (!p) p = (uint8_t *)malloc(bytes);
    if (!p) { f.close(); dbg("[font] oom %u\n", (unsigned)bytes); return; }
    size_t got = f.read(p, bytes);
    f.close();
    if (got != bytes) { free(p); dbg("[font] short read %u/%u\n", (unsigned)got, (unsigned)bytes); return; }
    g_sdFont = p; g_sdFontCount = n;
    dbg("[font] sd font %u glyphs, %u bytes\n", (unsigned)n, (unsigned)bytes);
}

static const CnGlyph *findGlyph(uint16_t cp) {
    int lo = 0, hi = FONT_CN_COUNT - 1;
    while (lo <= hi) {
        int mid = (lo + hi) >> 1;
        uint16_t v = g_cnFont[mid].cp;
        if (v == cp) return &g_cnFont[mid];
        if (v < cp) lo = mid + 1; else hi = mid - 1;
    }
    if (g_sdFont && g_sdFontCount) {          // 内置没有就查 SD 全字库
        const SdGlyph *tab = (const SdGlyph *)g_sdFont;
        int a = 0, b = (int)g_sdFontCount - 1;
        while (a <= b) {
            int m = (a + b) >> 1;
            uint16_t v = tab[m].cp;
            if (v == cp) { g_glyphTmp.cp = v; memcpy(g_glyphTmp.bmp, tab[m].bmp, 32); return &g_glyphTmp; }
            if (v < cp) a = m + 1; else b = m - 1;
        }
    }
    return nullptr;
}
static void drawGlyph(int x, int y, const CnGlyph *g, uint16_t color) {
    // 逐像素 drawPixel 每个点都是一次 SPI 寻址，一个字 256 点 ≈ 1.5ms；
    // 改成先拼 16x16 缓冲，再用"透明色"推一次：一个字一次传输。
    static uint16_t cell[16 * 16];
    const uint16_t SENT = 0xF81F;           // 洋红哨兵＝透明
    if (color == SENT) return;
    for (int i = 0; i < 256; i++) cell[i] = SENT;
    for (int row = 0; row < 16; row++) {
        uint16_t bits = ((uint16_t)g->bmp[row * 2] << 8) | g->bmp[row * 2 + 1];
        if (!bits) continue;
        for (int col = 0; col < 16; col++)
            if (bits & (1 << (15 - col))) cell[row * 16 + col] = color;
    }
    M5.Display.pushImage(x, y, 16, 16, cell, SENT);
}
// 缺字占位：16x16 里画一个虚线小方框，一眼能看出"这里有字但字库没有"
static void drawMissingGlyph(int x, int y, uint16_t color) {
    for (int i = 3; i < 13; i += 2) {
        M5.Display.drawPixel(x + i, y + 3, color);
        M5.Display.drawPixel(x + i, y + 12, color);
        M5.Display.drawPixel(x + 3, y + i, color);
        M5.Display.drawPixel(x + 12, y + i, color);
    }
}
static int utf8Decode(const char *s, int &cp) {
    uint8_t c = (uint8_t)s[0];
    if (!c) { cp = 0; return 0; }
    if (c < 0x80) { cp = c; return 1; }
    int len = (c & 0xE0) == 0xC0 ? 2 : (c & 0xF0) == 0xE0 ? 3 : 4;
    cp = c & (len == 2 ? 0x1F : len == 3 ? 0x0F : 0x07);
    for (int i = 1; i < len; i++) cp = (cp << 6) | ((uint8_t)s[i] & 0x3F);
    return len;
}
static int textWidthCN(const String &s) {
    int w = 0, i = 0;
    while (i < (int)s.length()) {
        int cp; int n = utf8Decode(s.c_str() + i, cp);
        if (!n) break;
        w += (cp < 0x80) ? 6 : 16;
        i += n;
    }
    return w;
}
static void drawTextCN(int x, int y, const String &s, uint16_t color) {
    M5.Display.setTextColor(color);
    int i = 0, cx = x;
    while (i < (int)s.length()) {
        int cp; int n = utf8Decode(s.c_str() + i, cp);
        if (!n) break;
        if (cp < 0x80) { M5.Display.drawChar((char)cp, cx, y); cx += 6; }
        else {
            const CnGlyph *g = findGlyph((uint16_t)cp);
            if (g) drawGlyph(cx, y, g, color);
            else   drawMissingGlyph(cx, y, color);   // 缺字画空心框，绝不静默留白
            cx += 16;
        }
        i += n;
    }
}

// ---- 壁纸：真 Bliss（320x240 RGB565，高字节在前），由 src/bliss.bin 编进固件 ----
extern const uint8_t bliss_bin_start[] asm("_binary_src_bliss_bin_start");
static const int WALL_W = 320, WALL_H = 240;
static uint16_t g_wallRow[WALL_W * 20];      // 20 行条带缓冲，12.8KB
static uint16_t *g_wallBuf = nullptr;        // 整幅壁纸副本（PSRAM），整屏贴图用

static void wallInit() {
    if (g_wallBuf) return;
    g_wallBuf = (uint16_t *)heap_caps_malloc((size_t)WALL_W * WALL_H * 2, MALLOC_CAP_SPIRAM);
    if (g_wallBuf) memcpy(g_wallBuf, bliss_bin_start, (size_t)WALL_W * WALL_H * 2);
    dbg("[wall] %s\n", g_wallBuf ? "psram ok" : "psram fail, use flash strips");
}

// 从壁纸里取一块直接贴屏（按 20 行一带，把 190 次小传输压到 10 次）
static void wallBlit(int x, int y, int w, int h) {
    if (M5.Display.width() != WALL_W || M5.Display.height() != WALL_H) return;
    const uint8_t *base = g_wallBuf ? (const uint8_t *)g_wallBuf : bliss_bin_start;
    for (int band = 0; band < h; band += 20) {
        int rows = (band + 20 <= h) ? 20 : (h - band);
        for (int r = 0; r < rows; r++) {
            int sy = y + band + r;
            memcpy(g_wallRow + (size_t)r * w,
                   base + ((size_t)sy * WALL_W + x) * 2, (size_t)w * 2);
        }
        M5.Display.pushImage(x, y + band, w, rows, g_wallRow);
    }
}

static void drawWallpaper(int W, int H, int taskbarH) {
    if (W == WALL_W && H == WALL_H) {
        if (g_wallBuf) {                       // PSRAM 副本：一次推完
            M5.Display.pushImage(0, 0, WALL_W, WALL_H, g_wallBuf);
            return;
        }
        const uint8_t *p = bliss_bin_start;
        for (int y = 0; y < WALL_H; y += 20) {
            int rows = (y + 20 <= WALL_H) ? 20 : (WALL_H - y);
            memcpy(g_wallRow, p + (size_t)y * WALL_W * 2, (size_t)rows * WALL_W * 2);
            M5.Display.pushImage(0, y, WALL_W, rows, g_wallRow);
        }
        return;
    }
    // 非 320x240 时的兜底：旧的渐变草地
    int grassTop = H - taskbarH - 56;
    const int BAND = 8;
    for (int y = 0; y < grassTop; y += BAND) {
        int hh = (y + BAND <= grassTop) ? BAND : (grassTop - y);
        int t = y * 255 / grassTop;
        uint16_t c = rgb565(30 + t * 90 / 255, 90 + t * 120 / 255, 200);
        M5.Display.fillRect(0, y, W, hh, c);
    }
    M5.Display.fillRect(0, grassTop, W, H - taskbarH - grassTop, rgb565(34, 139, 34));
}

// XP 风格小图标（24x24，基元绘制），左上角 (x,y)
static void drawIconGlyph(int i, int x, int y) {
    switch (i) {
    case ICON_COMPUTER: {                       // 我的电脑：显示器
        M5.Display.fillRect(x + 2, y + 2, 20, 14, rgb565(205, 205, 215));
        M5.Display.fillRect(x + 4, y + 4, 16, 10, rgb565(20, 80, 200));
        M5.Display.fillRect(x + 5, y + 5, 5, 3, rgb565(130, 175, 255));
        M5.Display.fillRect(x + 9, y + 16, 6, 3, rgb565(160, 160, 170));
        M5.Display.fillRect(x + 6, y + 19, 12, 2, rgb565(160, 160, 170));
        M5.Display.drawRect(x + 2, y + 2, 20, 14, BLACK);
        break;
    }
    case ICON_DOCS: {                           // 文件：黄色文件夹
        M5.Display.fillRect(x + 2, y + 4, 9, 4, rgb565(225, 175, 40));
        M5.Display.fillRect(x + 2, y + 7, 20, 13, rgb565(250, 205, 75));
        M5.Display.fillRect(x + 2, y + 10, 20, 10, rgb565(255, 225, 120));
        M5.Display.drawRect(x + 2, y + 7, 20, 13, rgb565(150, 110, 20));
        break;
    }
    case ICON_NOTEPAD: {                        // 记事本：白纸蓝标题
        M5.Display.fillRect(x + 4, y + 2, 16, 20, WHITE);
        M5.Display.fillRect(x + 4, y + 2, 16, 4, rgb565(10, 92, 214));
        for (int ly = 9; ly <= 18; ly += 3)
            M5.Display.drawFastHLine(x + 6, y + ly, 12, rgb565(150, 150, 160));
        M5.Display.drawRect(x + 4, y + 2, 16, 20, BLACK);
        break;
    }
    case ICON_TRASH: {                          // 回收站：灰篓
        M5.Display.fillRect(x + 9, y + 1, 6, 2, rgb565(150, 150, 160));
        M5.Display.fillRect(x + 4, y + 3, 16, 3, rgb565(180, 180, 190));
        M5.Display.fillRect(x + 5, y + 6, 14, 15, rgb565(215, 215, 225));
        for (int vx = 8; vx <= 14; vx += 3)
            M5.Display.drawFastVLine(x + vx, y + 8, 11, rgb565(150, 150, 160));
        M5.Display.drawRect(x + 5, y + 6, 14, 15, rgb565(110, 110, 120));
        break;
    }
    case ICON_NETWORK: {                        // 网络：蓝色地球
        M5.Display.fillCircle(x + 12, y + 12, 10, rgb565(40, 120, 220));
        M5.Display.drawFastHLine(x + 3, y + 12, 18, rgb565(200, 225, 255));
        M5.Display.drawFastVLine(x + 12, y + 3, 18, rgb565(200, 225, 255));
        M5.Display.drawCircle(x + 12, y + 12, 6, rgb565(200, 225, 255));
        M5.Display.drawCircle(x + 12, y + 12, 10, rgb565(15, 60, 140));
        break;
    }
    case ICON_MUSIC: {                          // 音乐：八分音符
        M5.Display.fillCircle(x + 8, y + 18, 4, rgb565(20, 20, 30));
        M5.Display.fillRect(x + 11, y + 4, 2, 14, rgb565(20, 20, 30));
        M5.Display.fillRect(x + 11, y + 4, 7, 3, rgb565(20, 20, 30));
        M5.Display.fillRect(x + 14, y + 7, 4, 3, rgb565(20, 20, 30));
        break;
    }
    case ICON_QQ: {                             // QQ：企鹅（黑身白肚红围巾）
        M5.Display.fillCircle(x + 12, y + 10, 8, rgb565(20, 20, 30));
        M5.Display.fillCircle(x + 12, y + 16, 8, rgb565(20, 20, 30));
        M5.Display.fillCircle(x + 12, y + 17, 5, WHITE);
        M5.Display.fillRect(x + 5, y + 12, 14, 3, rgb565(220, 40, 40));
        M5.Display.fillRect(x + 9, y + 8, 2, 2, WHITE);
        M5.Display.fillRect(x + 13, y + 8, 2, 2, WHITE);
        M5.Display.fillRect(x + 10, y + 10, 4, 2, rgb565(250, 180, 40));
        break;
    }
    case ICON_CALC: {                           // 计算器：灰身+屏+键点
        M5.Display.fillRect(x + 4, y + 2, 16, 20, rgb565(180, 180, 190));
        M5.Display.fillRect(x + 6, y + 4, 12, 5, rgb565(190, 220, 190));
        for (int r = 0; r < 3; r++)
            for (int c = 0; c < 3; c++)
                M5.Display.fillRect(x + 6 + c * 4, y + 11 + r * 4, 3, 3, rgb565(90, 90, 100));
        M5.Display.drawRect(x + 4, y + 2, 16, 20, rgb565(90, 90, 100));
        break;
    }
    case ICON_CMD: {                            // 命令行：黑窗 + 绿色提示符
        M5.Display.fillRect(x + 2, y + 3, 20, 18, rgb565(15, 15, 20));
        M5.Display.drawRect(x + 2, y + 3, 20, 18, rgb565(120, 120, 130));
        M5.Display.fillRect(x + 4, y + 2, 16, 2, rgb565(10, 92, 214));
        for (int ly = 8; ly <= 18; ly += 4)
            M5.Display.drawFastHLine(x + 4, y + ly, 8, rgb565(120, 220, 120));
        break;
    }
    case ICON_MINE: {                           // 扫雷：灰盘 + 黑雷 + 小旗
        M5.Display.fillRect(x + 2, y + 3, 20, 18, rgb565(200, 200, 200));
        M5.Display.drawRect(x + 2, y + 3, 20, 18, rgb565(110, 110, 120));
        M5.Display.fillCircle(x + 10, y + 13, 5, BLACK);
        M5.Display.drawFastVLine(x + 10, y + 6, 14, BLACK);
        M5.Display.drawFastHLine(x + 4, y + 13, 13, BLACK);
        M5.Display.fillRect(x + 18, y + 7, 1, 6, BLACK);              // 旗杆
        M5.Display.fillTriangle(x + 19, y + 7, x + 19, y + 11, x + 23, y + 9, rgb565(200, 0, 0));
        break;
    }
    }
}

static int appIconIndex(int id) {
    switch (id) {
        case APP_NOTEPAD: return ICON_NOTEPAD;
        case APP_ABOUT:   return ICON_COMPUTER;
        case APP_FILES:   return ICON_DOCS;
        case APP_NETWORK: return ICON_NETWORK;
        case APP_MUSIC:   return ICON_MUSIC;
        case APP_TRASH:   return ICON_TRASH;
        case APP_QQ:      return ICON_QQ;
        case APP_CALC:    return ICON_CALC;
        case APP_MINE:    return ICON_MINE;
        case APP_CMD:     return ICON_CMD;
    }
    return 0;
}

static void drawIcons(int W, int H, int taskbarH) {
    M5.Display.setTextSize(1);
    const int colX[2] = {12, 82};       // 两列，第二列往左靠
    const int rowY[4] = {8, 60, 112, 164};   // 四行，行距 52 容纳图标24+标签16+间距
    for (int i = 0; i < ICON_COUNT; i++) {
        int x = colX[i % 2];
        int y = rowY[i / 2];
        if (y > H - taskbarH - 44) break;
        bool focused = (g_activeApp == APP_DESKTOP && i == g_focusIcon);
        // XP：选中时整块（图标+文字）铺半深蓝，图标和文字再压在上面
        if (focused) {
            M5.Display.fillRoundRect(x - 4, y - 4, 32, 32, 3, rgb565(49, 106, 197));
            M5.Display.drawRoundRect(x - 4, y - 4, 32, 32, 3, rgb565(110, 160, 235));
        }
        drawIconGlyph(i, x, y);
        const char *lab = ICON_LABEL[i];
        int lw = textWidthCN(lab);
        int lx = x + 12 - lw / 2;
        if (focused) M5.Display.fillRect(lx - 3, y + 24, lw + 6, 20, rgb565(49, 106, 197));
        M5.Display.setTextDatum(top_left);
        drawTextCN(lx + 1, y + 28, lab, rgb565(16, 26, 52));   // 投影，XP 桌面文字都有
        drawTextCN(lx, y + 27, lab, WHITE);
    }
    M5.Display.setTextDatum(top_left);
}

// ---------- XP Luna 观感小工具 ----------
static uint16_t lerp565(uint16_t a, uint16_t b, int i, int n) {
    int ar = (a >> 11) & 0x1F, ag = (a >> 5) & 0x3F, ab = a & 0x1F;
    int br = (b >> 11) & 0x1F, bg = (b >> 5) & 0x3F, bb = b & 0x1F;
    int r  = ar + (br - ar) * i / n;
    int g  = ag + (bg - ag) * i / n;
    int bl = ab + (bb - ab) * i / n;
    return (uint16_t)((r << 11) | (g << 5) | bl);
}
static void vGrad(int x, int y, int w, int h, uint16_t top, uint16_t bot) {
    int n = h > 1 ? h - 1 : 1;
    for (int i = 0; i < h; i++) M5.Display.drawFastHLine(x, y + i, w, lerp565(top, bot, i, n));
}
static void hGrad(int x, int y, int w, int h, uint16_t l, uint16_t r) {
    int n = w > 1 ? w - 1 : 1;
    for (int i = 0; i < w; i++) M5.Display.drawFastVLine(x + i, y, h, lerp565(l, r, i, n));
}

// XP 开始按钮：圆角绿块 + 四色小旗 + “开始”
static void drawStartButton(int x, int y, int w, int h, bool pressed) {
    M5.Display.fillRoundRect(x, y, w, h, 7, pressed ? rgb565(46, 116, 40) : rgb565(74, 160, 58));
    M5.Display.fillRoundRect(x + 1, y + 1, w - 2, h - 4, 6, pressed ? rgb565(58, 132, 46) : rgb565(96, 184, 72));
    M5.Display.drawRoundRect(x, y, w, h, 7, rgb565(30, 88, 30));
    // 四色旗：2×2 小方块
    int fx = x + 5, fy = y + h / 2 - 4;
    M5.Display.fillRect(fx, fy, 5, 4, rgb565(230, 80, 60));
    M5.Display.fillRect(fx + 6, fy, 5, 4, rgb565(90, 200, 90));
    M5.Display.fillRect(fx, fy + 5, 5, 4, rgb565(70, 140, 240));
    M5.Display.fillRect(fx + 6, fy + 5, 5, 4, rgb565(240, 210, 80));
    drawTextCN(x + 20, y + (h - 16) / 2 + 1, "开始", WHITE);
}

static void drawTaskbarBase(int W, int H) {
    int h = 28;
    int y0 = H - h;
    vGrad(0, y0, W, h, rgb565(46, 118, 224), rgb565(18, 56, 152));
    M5.Display.drawFastHLine(0, y0, W, rgb565(120, 175, 250));      // 顶部高光
    M5.Display.drawFastHLine(0, y0 + 1, W, rgb565(70, 135, 228));

    // 开始按钮（按下时变暗）
    drawStartButton(2, y0 + 2, 58, h - 4, g_startOpen);

    // 已打开应用按钮：Luna 圆角渐变，激活为压下的深蓝
    int bx = 64;
    for (int id = 1; id <= APP_CMD; id++) {
        if (!(g_openMask & appBit(id))) continue;
        bool act = (g_activeApp == id);
        bool min = (g_minMask & appBit(id));
        int bw = 26, bh = h - 6, by = y0 + 3;
        if (act) vGrad(bx, by, bw, bh, rgb565(24, 62, 150), rgb565(12, 38, 104));
        else if (min) vGrad(bx, by, bw, bh, rgb565(52, 96, 168), rgb565(36, 68, 132));
        else vGrad(bx, by, bw, bh, rgb565(88, 158, 236), rgb565(42, 104, 200));
        M5.Display.drawRoundRect(bx, by, bw, bh, 3, act ? rgb565(20, 48, 118) : rgb565(120, 175, 242));
        drawIconGlyph(appIconIndex(id), bx + 1, by + 1);
        bx += bw + 2;
        if (bx > W - 74) break;
    }

    // 时钟区：分隔线 + 略深的底
    int cx = W - 46;
    M5.Display.drawFastVLine(cx, y0 + 4, h - 8, rgb565(30, 78, 170));
    M5.Display.drawFastVLine(cx + 1, y0 + 4, h - 8, rgb565(70, 130, 224));
}

static void drawClock(int W, int H) {
    int h = 28, y0 = H - h;
    int cx = W - 46;
    vGrad(cx + 2, y0 + 2, W - cx - 4, h - 4, rgb565(32, 92, 200), rgb565(16, 52, 146));
    uint32_t sec = (g_baseClockSec + (millis() - g_bootMs) / 1000) % 86400;
    int hh = sec / 3600 % 24;
    int mm = (sec / 60) % 60;
    char clk[8];
    snprintf(clk, sizeof(clk), "%02d:%02d", hh, mm);
    M5.Display.setTextColor(WHITE);
    M5.Display.setTextSize(1);
    M5.Display.setTextDatum(top_left);
    M5.Display.drawString(clk, cx + 8, y0 + h / 2 - 4);
    M5.Display.setTextDatum(top_left);
}

static void drawTaskbar(int W, int H) {
    drawTaskbarBase(W, H);
    drawClock(W, H);
}

// XP 窗口标题栏底色：蓝渐变 + 顶部高光（各窗口共用）
static void xpTitleBg(int wx, int wy, int ww) {
    vGrad(wx, wy, ww, 18, rgb565(46, 116, 228), rgb565(10, 56, 162));
    M5.Display.drawFastHLine(wx, wy, ww, rgb565(150, 196, 252));
    M5.Display.drawFastHLine(wx, wy + 17, ww, rgb565(8, 40, 120));
}

static void drawNotepad(int W, int H, int taskbarH) {
    int wx = 16, wy = 24, ww = W - 32, wh = H - taskbarH - 40;
    if (wh < 60) wh = 60;
    M5.Display.fillRect(wx - 1, wy - 1, ww + 2, wh + 2, rgb565(84, 120, 190));
    M5.Display.fillRect(wx, wy, ww, wh, WHITE);
    xpTitleBg(wx, wy, ww);
    M5.Display.setTextSize(1);
    M5.Display.setTextDatum(top_left);
    drawTextCN(wx + 6, wy + 1, "记事本 - 无标题", WHITE);

    M5.Display.setTextColor(BLACK);
    int lineH = 12;
    int ty = wy + 24;
    int maxLines = (wh - 24) / lineH;
    int startX = wx + 6;

    // 折行布局 + 光标所在可视行，滚动跟随光标
    layoutWrap();
    int li = caretWrapLine();
    if (li < 0) li = 0;
    if (li < g_noteScroll) g_noteScroll = li;
    if (li >= g_noteScroll + maxLines) g_noteScroll = li - maxLines + 1;
    int maxScroll = g_wrapCount - maxLines; if (maxScroll < 0) maxScroll = 0;
    if (g_noteScroll > maxScroll) g_noteScroll = maxScroll;
    if (g_noteScroll < 0) g_noteScroll = 0;

    for (int r = 0; r < maxLines; r++) {
        int wl = g_noteScroll + r;
        if (wl >= g_wrapCount) break;
        String seg = g_text.substring(g_wrap[wl].start, g_wrap[wl].start + g_wrap[wl].len);
        drawTextCN(startX, ty + r * lineH, seg, BLACK);
    }

    // 光标：按 g_cursor 下标定位到所在可视行与列偏移（相对滚动起点）
    int caretCol = g_cursor - g_wrap[li].start;
    if (caretCol < 0) caretCol = 0;
    String lineStr = g_text.substring(g_wrap[li].start, g_wrap[li].start + g_wrap[li].len);
    String prefix = lineStr.substring(0, caretCol);
    int caretX = startX + textWidthCN(prefix) - 2;
    if (caretX < startX) caretX = startX;
    int caretRow = li - g_noteScroll;
    int caretY = ty + caretRow * lineH;
    if (caretRow >= 0 && caretRow < maxLines) M5.Display.fillRect(caretX, caretY + 1, 2, 8, BLACK);
}

static void drawAbout(int W, int H, int taskbarH) {
    int wx = 16, wy = 24, ww = W - 32, wh = H - taskbarH - 40;
    if (wh < 60) wh = 60;
    M5.Display.fillRect(wx - 1, wy - 1, ww + 2, wh + 2, rgb565(84, 120, 190));
    M5.Display.fillRect(wx, wy, ww, wh, WHITE);
    xpTitleBg(wx, wy, ww);
    M5.Display.setTextColor(WHITE);
    M5.Display.setTextSize(1);
    M5.Display.setTextDatum(top_left);
    drawTextCN(wx + 6, wy + 1, "关于 - 系统", WHITE);
    M5.Display.setTextColor(BLACK);

    int lx = wx + 10, ly = wy + 28, lh = 16;
    String lines[7];
    lines[0] = "M5Stack CoreS3 / StackChan";
    lines[1] = String("MAC: ") + WiFi.macAddress();
    lines[2] = "Screen: 320x240";
    lines[3] = String("RX packets: ") + g_rxCount;
    lines[4] = String("Free heap: ") + ESP.getFreeHeap();
    lines[5] = "FW: XP Desktop M4";
    lines[6] = "Ctrl+W to close";
    for (int i = 0; i < 7; i++) {
        M5.Display.drawString(lines[i], lx, ly + i * lh);
    }
}

static void drawFiles(int W, int H, int taskbarH) {
    int wx = 16, wy = 24, ww = W - 32, wh = H - taskbarH - 40;
    if (wh < 60) wh = 60;
    M5.Display.fillRect(wx - 1, wy - 1, ww + 2, wh + 2, rgb565(84, 120, 190));
    M5.Display.fillRect(wx, wy, ww, wh, WHITE);
    xpTitleBg(wx, wy, ww);
    M5.Display.setTextSize(1);
    M5.Display.setTextDatum(top_left);
    String title = "文件 - " + g_curDir;
    if (title.length() > 44) title = "文件 - ..." + title.substring(title.length() - 40);
    drawTextCN(wx + 6, wy + 1, title, WHITE);

    int lineH = 14, ty = wy + 24, startX = wx + 8;
    int maxLines = (wh - 38) / lineH;
    if (g_fileCount == 0) {
        M5.Display.setTextColor(BLACK);
        M5.Display.drawString("(empty)", startX, ty);
        return;
    }
    for (int i = 0; i < g_fileCount && i < maxLines; i++) {
        bool sel = (i == g_fileSel);
        if (sel) M5.Display.fillRect(wx + 4, ty + i * lineH, ww - 8, lineH, rgb565(220, 235, 255));
        String label = g_fileDir[i] ? g_fileName[i] + "/" : g_fileName[i];
        if (label.length() > 42) label = label.substring(0, 41) + "..";
        M5.Display.setTextColor(sel ? rgb565(10, 92, 214) : BLACK);
        M5.Display.drawString(label, startX, ty + i * lineH + 2);
    }
    M5.Display.setTextColor(rgb565(90, 90, 100));
    M5.Display.drawString("Enter:open  Ctrl+D:delete to trash", startX, wy + wh - 14);
}

static void drawTrash(int W, int H, int taskbarH) {
    int wx = 16, wy = 24, ww = W - 32, wh = H - taskbarH - 40;
    if (wh < 60) wh = 60;
    M5.Display.fillRect(wx - 1, wy - 1, ww + 2, wh + 2, rgb565(84, 120, 190));
    M5.Display.fillRect(wx, wy, ww, wh, WHITE);
    xpTitleBg(wx, wy, ww);
    M5.Display.setTextSize(1);
    M5.Display.setTextDatum(top_left);
    drawTextCN(wx + 6, wy + 1, "回收站", WHITE);

    int lineH = 14, ty = wy + 24, startX = wx + 8;
    int maxLines = (wh - 38) / lineH;
    if (g_trashCount == 0) {
        M5.Display.setTextColor(BLACK);
        M5.Display.drawString("(empty)", startX, ty);
    }
    int top = g_trashSel - maxLines + 1; if (top < 0) top = 0;
    for (int r = 0; r < maxLines; r++) {
        int i = top + r; if (i >= g_trashCount) break;
        bool sel = (i == g_trashSel);
        if (sel) M5.Display.fillRect(wx + 4, ty + r * lineH, ww - 8, lineH, rgb565(220, 235, 255));
        String label = baseName(g_trashOrig[i]);
        if (label.length() > 42) label = label.substring(0, 41) + "..";
        M5.Display.setTextColor(sel ? rgb565(10, 92, 214) : BLACK);
        M5.Display.drawString(label, startX, ty + r * lineH + 2);
    }
    M5.Display.setTextColor(rgb565(90, 90, 100));
    M5.Display.drawString("Enter:restore  Ctrl+D:delete forever", startX, wy + wh - 14);
}

static void drawField(int x, int y, int w, const String &text, bool active) {
    M5.Display.fillRect(x, y, w, 16, WHITE);
    M5.Display.drawRect(x, y, w, 16, active ? rgb565(10, 92, 214) : rgb565(150, 150, 150));
    M5.Display.setTextColor(BLACK);
    M5.Display.drawString(text, x + 4, y + 3);
}

static void drawNetwork(int W, int H, int taskbarH) {
    int wx = 28, wy = 28, ww = W - 56, wh = H - taskbarH - 52;
    if (wh < 70) wh = 70;
    M5.Display.fillRect(wx - 1, wy - 1, ww + 2, wh + 2, rgb565(84, 120, 190));
    M5.Display.fillRect(wx, wy, ww, wh, WHITE);
    xpTitleBg(wx, wy, ww);
    M5.Display.setTextColor(WHITE);
    M5.Display.setTextDatum(top_left);
    drawTextCN(wx + 6, wy + 1, "网络连接", WHITE);

    int lx = wx + 14, fx = lx + 64, fw = ww - 14 - 64;
    int ty = wy + 30;
    M5.Display.setTextColor(BLACK);
    drawTextCN(lx, ty + 3, "用户名", BLACK);
    drawField(fx, ty, fw, g_netUser, g_netField == 0);
    drawTextCN(lx, ty + 33, "密码", BLACK);
    String mask;
    for (int i = 0; i < g_netPass.length(); i++) mask += "*";
    drawField(fx, ty + 30, fw, mask, g_netField == 1);

    // 附近 2.4G 网络：↑↓ 选，Enter 直接填进用户名（省得在键盘上敲 SSID）
    int ly = ty + 52;
    if (g_apCount) {
        drawTextCN(lx, ly, "附近WiFi ↑↓选 Enter填入", rgb565(96, 106, 126));
        for (int i = 0; i < g_apCount; i++) {
            int ry = ly + 15 + i * 17;
            bool sel = (i == g_apSel);
            if (sel) M5.Display.fillRect(lx - 3, ry - 1, ww - 22, 17, rgb565(10, 92, 214));
            String s = g_apSsid[i];
            while (textWidthCN(s) > ww - 96 && s.length() > 2) s.remove(s.length() - 1);
            drawTextCN(lx, ry, s, sel ? WHITE : BLACK);
            char rs[14];
            snprintf(rs, sizeof rs, "%d", (int)g_apRssi[i]);
            M5.Display.setTextColor(sel ? WHITE : rgb565(130, 130, 130));
            M5.Display.drawString(rs, lx + ww - 58, ry + 3);
        }
    }

    String st = g_netAuto ? "AUTO  " : "MANUAL  ";
    st += g_netMsg.length() ? g_netMsg : String("Enter=Dial  Tab=Field");
    drawTextCN(lx, wy + wh - 17, st, BLACK);
}

static void fmtTime(uint32_t sec, char *buf) {
    snprintf(buf, 8, "%02u:%02u", (unsigned)(sec / 60), (unsigned)(sec % 60));
}

// 千千静听风格播放器
// 音乐动态区（频谱 + 进度/时间），供整窗绘制与局部刷新共用
static void drawMusicMeters(int W, int H, int taskbarH) {
    int wx = 8, wy = 6, ww = W - 16;
    // 频谱条（播放时跳动）
    int sy = wy + 60, sh = 16, bars = 20, bw = (ww - 16) / bars;
    M5.Display.fillRect(wx + 4, sy - 2, ww - 8, sh + 4, rgb565(10, 14, 24));
    for (int i = 0; i < bars; i++) {
        int hgt;
        if (g_mp3Playing && !g_paused) {
            uint32_t t = millis() / 90 + i * 7;
            hgt = 3 + (int)((sin(t * 0.7) + 1.0) * 0.5 * (sh - 3)) + (i % 3);
            if (hgt > sh) hgt = sh;
        } else hgt = 2;
        int bx = wx + 8 + i * bw;
        M5.Display.fillRect(bx, sy + sh - hgt, bw - 2, hgt, rgb565(40, 200 - i * 4, 120 + i * 4));
    }
    // 进度条 + 时间
    int py = wy + 82;
    M5.Display.fillRect(wx + 4, py - 2, ww - 8, 14, rgb565(28, 32, 44));
    uint32_t elapsed = audioElapsedSec();
    float frac = 0; uint32_t total = 0;
    if (g_mp3File && g_mp3Playing) {
        size_t sz = g_mp3File->getSize(), pos = g_mp3File->getPos();
        if (sz > 0) frac = (float)pos / (float)sz;
        total = (uint32_t)(sz * 8 / 128000);
    }
    char ebuf[8], tbuf[8]; fmtTime(elapsed, ebuf); fmtTime(total, tbuf);
    M5.Display.setTextColor(rgb565(200, 210, 230)); M5.Display.setTextSize(1);
    M5.Display.setTextDatum(middle_left);  M5.Display.drawString(ebuf, wx + 8, py + 5);
    M5.Display.setTextDatum(middle_right); M5.Display.drawString(tbuf, wx + ww - 8, py + 5);
    int tx0 = wx + 46, tx1 = wx + ww - 46, tw = tx1 - tx0;
    M5.Display.fillRect(tx0, py + 3, tw, 5, rgb565(50, 60, 80));
    M5.Display.fillRect(tx0, py + 3, (int)(tw * frac), 5, rgb565(80, 220, 255));
    M5.Display.fillCircle(tx0 + (int)(tw * frac), py + 5, 4, rgb565(220, 240, 255));
    M5.Display.setTextDatum(top_left);
}

static void drawMusic(int W, int H, int taskbarH) {
    int wx = 8, wy = 6, ww = W - 16, wh = H - taskbarH - 32;   // 底 208 < 212
    if (wh < 120) wh = 120;
    M5.Display.fillRect(wx - 1, wy - 1, ww + 2, wh + 2, rgb565(70, 80, 100));
    M5.Display.fillRect(wx, wy, ww, wh, rgb565(28, 32, 44));
    // 标题栏
    M5.Display.fillRect(wx, wy, ww, 18, rgb565(40, 90, 180));
    M5.Display.setTextDatum(top_left);
    drawTextCN(wx + 6, wy + 1, "千千静听", WHITE);
    M5.Display.fillRect(wx + ww - 18, wy + 2, 14, 14, rgb565(200, 60, 50));
    M5.Display.drawLine(wx + ww - 15, wy + 5, wx + ww - 7, wy + 13, WHITE);
    M5.Display.drawLine(wx + ww - 7, wy + 5, wx + ww - 15, wy + 13, WHITE);

    // 当前曲目信息
    String artist = "", title = "未选择";
    if (g_mp3Count > 0) {
        String bn = baseName(g_mp3List[g_mp3Index]);
        int dot = bn.lastIndexOf('.'); if (dot > 0) bn = bn.substring(0, dot);
        int sep = bn.indexOf(" - ");
        if (sep > 0) { artist = bn.substring(0, sep); title = bn.substring(sep + 3); }
        else title = bn;
    }
    int iy = wy + 22;
    M5.Display.fillRect(wx + 4, iy, ww - 8, 34, rgb565(10, 14, 24));
    String tshow = title; if (textWidthCN(tshow) > ww - 24) {
        while (tshow.length() && textWidthCN(tshow) > ww - 40) tshow.remove(tshow.length() - 1);
        tshow += "..";
    }
    drawTextCN(wx + 10, iy + 2, tshow, rgb565(80, 220, 255));
    drawTextCN(wx + 10, iy + 20, artist.length() ? artist : String("未知歌手"), rgb565(150, 160, 180));

    drawMusicMeters(W, H, taskbarH);

    // 传输按钮：上一首 / 播放 / 暂停 / 停止 / 下一首
    int by = wy + 96, bh = 22, bwid = 48, gap = (ww - 16 - bwid * 5) / 4;
    int bx0 = wx + 8;
    bool playing = g_mp3Playing && !g_paused, paused = g_mp3Playing && g_paused;
    for (int b = 0; b < 5; b++) {
        int x = bx0 + b * (bwid + gap);
        uint16_t bg = rgb565(50, 60, 80);
        if ((b == 1 && playing) || (b == 2 && paused)) bg = rgb565(30, 120, 70);
        M5.Display.fillRoundRect(x, by, bwid, bh, 4, bg);
        M5.Display.drawRoundRect(x, by, bwid, bh, 4, rgb565(100, 120, 150));
        int cx = x + bwid / 2, cy = by + bh / 2;
        uint16_t ic = WHITE;
        if (b == 0) { M5.Display.fillTriangle(cx + 4, cy - 6, cx + 4, cy + 6, cx - 4, cy, ic); M5.Display.fillRect(cx - 7, cy - 6, 2, 12, ic); }
        else if (b == 1) { M5.Display.fillTriangle(cx - 4, cy - 7, cx - 4, cy + 7, cx + 7, cy, rgb565(120, 255, 150)); }
        else if (b == 2) { M5.Display.fillRect(cx - 5, cy - 6, 3, 12, ic); M5.Display.fillRect(cx + 2, cy - 6, 3, 12, ic); }
        else if (b == 3) { M5.Display.fillRect(cx - 5, cy - 5, 10, 10, rgb565(255, 120, 100)); }
        else { M5.Display.fillTriangle(cx - 4, cy - 6, cx - 4, cy + 6, cx + 4, cy, ic); M5.Display.fillRect(cx + 5, cy - 6, 2, 12, ic); }
    }

    // 音量
    int vy = wy + 124;
    M5.Display.setTextDatum(top_left);
    drawTextCN(wx + 8, vy - 2, "音量", rgb565(200, 210, 230));
    int vx0 = wx + 50, vx1 = wx + ww - 40, vw = vx1 - vx0;
    M5.Display.fillRect(vx0, vy + 4, vw, 5, rgb565(50, 60, 80));
    M5.Display.fillRect(vx0, vy + 4, vw * g_volume / 255, 5, rgb565(255, 180, 60));
    M5.Display.fillCircle(vx0 + vw * g_volume / 255, vy + 6, 4, rgb565(255, 220, 150));
    char vol[8]; snprintf(vol, sizeof(vol), "%d", g_volume * 100 / 255);
    M5.Display.setTextColor(rgb565(200, 210, 230)); M5.Display.setTextDatum(middle_right);
    M5.Display.drawString(vol, wx + ww - 8, vy + 6);

    // 播放列表（3 行可视，跟随选中滚动）
    int ly = wy + 142, lineH = 18, maxLines = (wh - 146) / lineH;
    if (maxLines < 1) maxLines = 1;
    int top = g_mp3Index - 1; if (top < 0) top = 0;
    if (top > g_mp3Count - maxLines) top = g_mp3Count - maxLines; if (top < 0) top = 0;
    M5.Display.setTextDatum(top_left);
    if (g_mp3Count == 0) {
        drawTextCN(wx + 10, ly, "无音频文件（卡 /mp3 目录）", rgb565(150, 160, 180));
    }
    for (int r = 0; r < maxLines; r++) {
        int i = top + r; if (i >= g_mp3Count) break;
        bool sel = (i == g_mp3Index), cur = (i == g_mp3Index && g_mp3Playing);
        int ry = ly + r * lineH;
        if (sel) M5.Display.fillRect(wx + 4, ry, ww - 8, lineH - 1, rgb565(40, 70, 120));
        String nm = baseName(g_mp3List[i]);
        int dot = nm.lastIndexOf('.'); if (dot > 0) nm = nm.substring(0, dot);
        String mark = cur ? (g_paused ? "|| " : "> ") : "  ";
        String line = mark + nm;
        if (textWidthCN(line) > ww - 20) {
            while (line.length() && textWidthCN(line) > ww - 32) line.remove(line.length() - 1);
            line += "..";
        }
        drawTextCN(wx + 10, ry + 1, line, cur ? rgb565(120, 255, 150) : (sel ? WHITE : rgb565(180, 190, 210)));
    }

    // 底部按键提示
    M5.Display.setTextColor(rgb565(120, 130, 150)); M5.Display.setTextSize(1);
    M5.Display.setTextDatum(top_left);
    M5.Display.drawString("Enter:Play Sp:Pause -/=:Vol Fn:Track ^W:Close", wx + 6, wy + wh - 12);
    M5.Display.setTextDatum(top_left);
}

static void drawStatusLine(int W, int taskbarH) {
    if (millis() >= g_statusUntil || g_statusMsg.length() == 0) return;
    int H = M5.Display.height();
    int y = H - taskbarH - 16;
    M5.Display.fillRect(8, y, W - 16, 14, rgb565(240, 240, 200));
    M5.Display.setTextColor(BLACK);
    M5.Display.setTextSize(1);
    M5.Display.setTextDatum(middle_left);
    M5.Display.drawString(g_statusMsg, 12, y + 7);
    M5.Display.setTextDatum(top_left);
}

static void drawQQ(int W, int H, int taskbarH) {
    int wx = 16, wy = 24, ww = W - 32, wh = H - taskbarH - 40;
    if (wh < 60) wh = 60;
    // 外框 + 底色
    M5.Display.fillRect(wx - 1, wy - 1, ww + 2, wh + 2, rgb565(84, 120, 190));
    M5.Display.fillRect(wx, wy, ww, wh, rgb565(245, 247, 250));
    xpTitleBg(wx, wy, ww);
    M5.Display.setTextSize(1);
    M5.Display.setTextDatum(top_left);

    if (g_qqStage == 0) {
        drawTextCN(wx + 6, wy + 2, "QQ 2002", WHITE);
    } else {
        drawTextCN(wx + 6, wy + 2, "buddy", WHITE);
        int bx = wx + ww - 52;
        M5.Display.fillRoundRect(bx, wy + 3, 46, 14, 5, rgb565(44, 128, 58));
        M5.Display.fillCircle(bx + 8, wy + 10, 3, rgb565(160, 250, 160));
        drawTextCN(bx + 15, wy + 1, "在线", WHITE);
    }

    if (g_qqStage == 0) {
        // ---- 好友列表 ----
        int ty = wy + 24;
        M5.Display.fillRect(wx + 4, ty, ww - 8, 36, rgb565(49, 106, 197));
        M5.Display.fillCircle(wx + 22, ty + 18, 12, rgb565(32, 112, 216));
        M5.Display.drawCircle(wx + 22, ty + 18, 12, rgb565(150, 200, 250));
        M5.Display.setTextColor(WHITE);
        M5.Display.setTextDatum(middle_center);
        M5.Display.drawString("h", wx + 22, ty + 18);
        M5.Display.setTextDatum(top_left);
        drawTextCN(wx + 40, ty + 2, "buddy", WHITE);
        drawTextCN(wx + 40, ty + 19, "在线", rgb565(190, 255, 190));
        M5.Display.drawFastHLine(wx + 4, ty + 42, ww - 8, rgb565(200, 212, 228));

        // ---- 底部状态栏：左边按键提示，右边网页地址 ----
        int sy = wy + wh - 16;
        M5.Display.fillRect(wx, sy, ww, 16, rgb565(211, 225, 245));
        M5.Display.drawFastHLine(wx, sy, ww, rgb565(157, 178, 206));
        drawTextCN(wx + 6, sy, "Enter 打开聊天", rgb565(60, 70, 90));
        char ip[48];
        if (WiFi.status() == WL_CONNECTED)
            snprintf(ip, sizeof ip, "网页 %s", WiFi.localIP().toString().c_str());
        else
            snprintf(ip, sizeof ip, "网页 未联网");
        int iw = textWidthCN(ip);
        drawTextCN(wx + ww - 6 - iw, sy, ip, rgb565(18, 88, 176));
    } else if (g_qqStage == 1) {
        // ---- 聊天：消息区 + 输入条 + 状态栏 ----
        int mx = wx + 6, my = wy + 24, mw = ww - 12;
        int mbot = wy + wh - 40;
        M5.Display.fillRect(mx, my, mw, mbot - my, WHITE);
        M5.Display.drawRect(mx, my, mw, mbot - my, rgb565(196, 200, 208));

        int lineH = 16;
        int rows = (mbot - my - 8) / lineH;
        if (rows < 1) rows = 1;
        int show = g_qqInboxCount < rows ? g_qqInboxCount : rows;
        for (int r = 0; r < show; r++) {
            int i = g_qqInboxCount - show + r;
            bool mine = !g_qqFromWeb[i];
            String t = g_qqText[i];
            while (t.length() && textWidthCN(t.c_str()) > mw - 28) t.remove(t.length() - 1);
            int tw = textWidthCN(t.c_str()) + 14;
            int bxx = mine ? (mx + mw - 6 - tw) : (mx + 6);
            int byy = my + 4 + r * lineH;
            M5.Display.fillRoundRect(bxx, byy, tw, 15, 4, mine ? rgb565(118, 188, 252) : rgb565(234, 239, 247));
            M5.Display.drawRoundRect(bxx, byy, tw, 15, 4, mine ? rgb565(88, 158, 230) : rgb565(198, 206, 218));
            drawTextCN(bxx + 7, byy - 1, t.c_str(), mine ? WHITE : rgb565(40, 40, 50));
        }
        if (show == 0) drawTextCN(mx + 8, my + 8, "还没有消息，Enter 发一句", rgb565(150, 150, 158));

        // 输入条：输入框 + 摄像头按钮
        int iy = wy + wh - 36;
        int fw = ww - 12 - 36;
        drawField(wx + 6, iy, fw, g_qqMsg, g_qqFocus == 0);
        int vx = wx + ww - 36, vw = 30, vh = 16, vy = iy;
        bool vs = (g_qqFocus == 1);
        M5.Display.fillRect(vx, vy, vw, vh, vs ? rgb565(10, 92, 214) : rgb565(228, 232, 238));
        M5.Display.drawRect(vx, vy, vw, vh, vs ? rgb565(10, 92, 214) : rgb565(170, 175, 185));
        uint16_t ic = vs ? WHITE : rgb565(70, 80, 95);
        M5.Display.fillRect(vx + 6, vy + 5, 10, 7, ic);
        M5.Display.fillTriangle(vx + 16, vy + 4, vx + 16, vy + 12, vx + 21, vy + 8, ic);

        // 状态栏
        int sy = wy + wh - 16;
        M5.Display.fillRect(wx, sy, ww, 16, rgb565(211, 225, 245));
        M5.Display.drawFastHLine(wx, sy, ww, rgb565(157, 178, 206));
        drawTextCN(wx + 6, sy, "Enter 发送   ←→切换   ^W关闭", rgb565(60, 70, 90));
    } else {
        // ---- 视频 ----
        drawTextCN(wx + 8, wy + 26, "视频通话中", rgb565(60, 60, 70));
        int sy = wy + wh - 16;
        M5.Display.fillRect(wx, sy, ww, 16, rgb565(211, 225, 245));
        M5.Display.drawFastHLine(wx, sy, ww, rgb565(157, 178, 206));
        drawTextCN(wx + 6, sy, "Ctrl+W 返回聊天", rgb565(60, 70, 90));
    }
}

static void drawCalc(int W, int H, int taskbarH) {
    int wx = 16, wy = 24, ww = W - 32, wh = H - taskbarH - 40;
    if (wh < 60) wh = 60;
    M5.Display.fillRect(wx - 1, wy - 1, ww + 2, wh + 2, rgb565(84, 120, 190));
    M5.Display.fillRect(wx, wy, ww, wh, rgb565(236, 233, 216));
    xpTitleBg(wx, wy, ww);
    M5.Display.setTextSize(1);
    M5.Display.setTextDatum(top_left);
    drawTextCN(wx + 6, wy + 1, "计算器", WHITE);
    // 显示屏
    M5.Display.fillRect(wx + 6, wy + 22, ww - 12, 22, WHITE);
    M5.Display.drawRect(wx + 6, wy + 22, ww - 12, 22, rgb565(120, 120, 120));
    M5.Display.setTextColor(BLACK);
    int dw = g_calcDisp.length() * 6;
    M5.Display.drawString(g_calcDisp, wx + ww - 12 - dw, wy + 29);
    // 键盘 4x5
    int bx = wx + 6, by = wy + 48, bw = (ww - 12 - 9) / 4, bh = 22, gap = 3;
    for (int i = 0; i < 20; i++) {
        int col = i % 4, row = i / 4;
        int x = bx + col * (bw + gap), y = by + row * (bh + gap);
        bool sel = (i == g_calcSel);
        M5.Display.fillRect(x, y, bw, bh, sel ? rgb565(10, 92, 214) : rgb565(245, 245, 245));
        M5.Display.drawFastHLine(x, y, bw, sel ? rgb565(10, 92, 214) : WHITE);
        M5.Display.drawFastVLine(x, y, bh, sel ? rgb565(10, 92, 214) : WHITE);
        M5.Display.drawFastHLine(x, y + bh - 1, bw, rgb565(140, 140, 140));
        M5.Display.drawFastVLine(x + bw - 1, y, bh, rgb565(140, 140, 140));
        M5.Display.setTextColor(sel ? WHITE : BLACK);
        int lw = strlen(CALC_BTN[i]) * 6;
        M5.Display.drawString(CALC_BTN[i], x + bw / 2 - lw / 2, y + 7);
    }
}

// 标题栏右侧的"剩余雷数 / 计时"，单独抽出来给局部刷新用
static void drawMineInfo(int wx, int wy, int ww) {
    int flags = 0;
    for (int i = 0; i < MW * MH; i++) if (g_mFlag[i]) flags++;
    uint32_t el = ((g_mDead || g_mWin) ? g_mEnd : millis()) - g_mT0;
    if (el > 999000) el = 999000;
    char info[32];
    snprintf(info, sizeof info, "%d/%d %lus", MN - flags, MN, (unsigned long)(el / 1000));
    M5.Display.fillRect(wx + ww - 84, wy, 84, 18, rgb565(0, 88, 230));
    M5.Display.setTextSize(1);
    M5.Display.setTextDatum(top_left);
    M5.Display.setTextColor(WHITE);
    M5.Display.drawString(info, wx + ww - (int)strlen(info) * 6 - 6, wy + 5);
}

static void drawMine(int W, int H, int taskbarH) {
    int wx = 16, wy = 24, ww = W - 32, wh = H - taskbarH - 40;
    if (wh < 150) wh = 150;
    M5.Display.fillRect(wx - 1, wy - 1, ww + 2, wh + 2, rgb565(84, 120, 190));
    M5.Display.fillRect(wx, wy, ww, wh, rgb565(236, 233, 216));
    xpTitleBg(wx, wy, ww);
    M5.Display.setTextSize(1);
    M5.Display.setTextDatum(top_left);
    drawTextCN(wx + 6, wy + 1, "扫雷", WHITE);
    drawMineInfo(wx, wy, ww);

    const int cs = 14;
    int gx = wx + (ww - MW * cs) / 2, gy = wy + 22;
    static const uint16_t NUMC[9] = {0,
        rgb565(0, 0, 220), rgb565(0, 130, 0), rgb565(210, 0, 0), rgb565(0, 0, 130),
        rgb565(130, 60, 0), rgb565(0, 130, 130), rgb565(20, 20, 20), rgb565(90, 90, 90)};
    for (int y = 0; y < MH; y++)
        for (int x = 0; x < MW; x++) {
            int i = y * MW + x, px = gx + x * cs, py = gy + y * cs;
            bool showMine = (g_mDead && g_mMine[i]);
            if (g_mOpen[i] || showMine) {
                M5.Display.fillRect(px, py, cs - 1, cs - 1, rgb565(202, 199, 190));
                if (g_mMine[i]) {
                    M5.Display.fillCircle(px + 6, py + 6, 3, BLACK);
                    M5.Display.drawFastVLine(px + 6, py + 1, 11, BLACK);
                    M5.Display.drawFastHLine(px + 1, py + 6, 11, BLACK);
                } else if (g_mCnt[i]) {
                    char nb[2] = {(char)('0' + g_mCnt[i]), 0};
                    M5.Display.setTextColor(NUMC[g_mCnt[i]]);
                    M5.Display.drawString(nb, px + 4, py + 3);
                }
            } else {
                M5.Display.fillRect(px, py, cs - 1, cs - 1, rgb565(190, 190, 190));
                M5.Display.drawFastHLine(px, py, cs - 1, WHITE);
                M5.Display.drawFastVLine(px, py, cs - 1, WHITE);
                M5.Display.drawFastHLine(px, py + cs - 2, cs - 1, rgb565(120, 120, 120));
                M5.Display.drawFastVLine(px + cs - 2, py, cs - 1, rgb565(120, 120, 120));
                if (g_mFlag[i]) {
                    M5.Display.drawFastVLine(px + 5, py + 3, 7, BLACK);
                    M5.Display.fillTriangle(px + 6, py + 3, px + 6, py + 8, px + 10, py + 5, rgb565(210, 0, 0));
                    M5.Display.drawFastHLine(px + 3, py + 10, 6, BLACK);
                }
            }
        }
    // 光标
    M5.Display.drawRect(gx + g_mcx * cs, gy + g_mcy * cs, cs - 1, cs - 1, rgb565(255, 150, 0));
    if (g_mDead || g_mWin)  // 结束时把光标框换成结果色，一眼能看出来
        M5.Display.drawRect(gx + g_mcx * cs, gy + g_mcy * cs, cs - 1, cs - 1,
                            g_mWin ? rgb565(0, 170, 70) : rgb565(220, 30, 30));

    const char *st = g_mDead ? "踩雷了 Enter 重开"
                   : g_mWin  ? "全清了！Enter 重开"
                             : "Enter 翻  F 插旗  R 重开";
    drawTextCN(wx + 6, wy + wh - 14, st,
               g_mDead ? rgb565(200, 30, 30) : g_mWin ? rgb565(0, 140, 60) : rgb565(120, 120, 130));
}

// ---------- 命令提示符（APP_CMD）----------
// 屏幕 / 网页 / 串口共用同一个执行器 cmdExec()，返回 '\n' 分隔的纯文本
#define CMD_ROWS 20
#define CMD_COLS 64
static char   g_cmdLog[CMD_ROWS][CMD_COLS];
static int    g_cmdLogN = 0, g_cmdHead = 0;
static String g_cmdIn;
static String g_cmdCwd = "/";
static String g_cmdHist[8];
static int    g_cmdHistN = 0, g_cmdHistPos = -1;
static uint32_t g_rebootAt = 0;

static const char *CMD_APP_NAME[] = {"桌面", "记事本", "关于", "文件", "网络", "音乐", "回收站", "QQ", "计算器", "扫雷", "命令"};

// 往环形日志里推一段文本（可含 \n）
static void cmdPush(const String &s) {
    int s0 = 0, n = (int)s.length();
    if (!n) return;
    for (;;) {
        int e = s.indexOf('\n', s0);
        if (e < 0) e = n;
        String line = s.substring(s0, e);
        if (line.length() > CMD_COLS - 1) line = line.substring(0, CMD_COLS - 1);
        strncpy(g_cmdLog[g_cmdHead], line.c_str(), CMD_COLS - 1);
        g_cmdLog[g_cmdHead][CMD_COLS - 1] = 0;
        g_cmdHead = (g_cmdHead + 1) % CMD_ROWS;
        if (g_cmdLogN < CMD_ROWS) g_cmdLogN++;
        if (e >= n) break;
        s0 = e + 1;
    }
}
static void cmdPrint(const String &s) { cmdPush(s); }

// 路径归一：拼 cwd，消掉 . 和 ..，去掉多余的 '/'
static String cmdNorm(const String &p) {
    String s = p;
    if (!s.length() || s[0] != '/') s = (g_cmdCwd == "/" ? String("/") : g_cmdCwd + "/") + p;
    String out = "/";
    int i = 0, n = (int)s.length();
    while (i < n) {
        while (i < n && s[i] == '/') i++;
        int j = i;
        while (j < n && s[j] != '/') j++;
        String seg = s.substring(i, j);
        i = j;
        if (!seg.length() || seg == ".") continue;
        if (seg == "..") { int k = out.lastIndexOf('/'); out = (k > 0) ? out.substring(0, k) : String("/"); continue; }
        if (out != "/") out += "/";
        out += seg;
    }
    return out;
}

static int cmdSplit(const String &s, String *out, int max) {
    int n = 0, i = 0, len = (int)s.length();
    while (i < len && n < max) {
        while (i < len && s[i] == ' ') i++;
        if (i >= len) break;
        int j = i;
        while (j < len && s[j] != ' ') j++;
        out[n++] = s.substring(i, j);
        i = j;
    }
    return n;
}

static String cmdDir(const String &arg) {
    if (!g_card) g_card = mountCard();
    if (!g_card) return "SD not mounted";
    String p = cmdNorm(arg.length() ? arg : ".");
    File d = g_card->open(p);
    if (!d) return String("not found: ") + p;
    if (!d.isDirectory()) { d.close(); return String("not a dir: ") + p; }
    String out = String(" Directory of ") + p + "\n";
    int files = 0, dirs = 0; size_t total = 0;
    for (File f = d.openNextFile(); f; f = d.openNextFile()) {
        String nm = f.name();
        int b = nm.lastIndexOf('/'); if (b >= 0) nm = nm.substring(b + 1);
        bool isDir = f.isDirectory(); size_t sz = isDir ? 0 : f.size();
        f.close();
        char b2[24];
        if (isDir) { out += "  <DIR>        "; dirs++; }
        else { snprintf(b2, sizeof b2, "%12u ", (unsigned)sz); out += b2; files++; total += sz; }
        out += nm + "\n";
    }
    d.close();
    char tail[80];
    snprintf(tail, sizeof tail, "%d file(s) %u bytes, %d dir(s)", files, (unsigned)total, dirs);
    out += tail;
    return out;
}

static String cmdType(const String &arg) {
    if (!arg.length()) return "usage: type <file>";
    if (!g_card) g_card = mountCard();
    if (!g_card) return "SD not mounted";
    String p = cmdNorm(arg);
    File f = g_card->open(p);
    if (!f || f.isDirectory()) return String("bad file: ") + p;
    String out;
    uint8_t buf[128];
    int n;
    while ((n = f.read(buf, sizeof buf)) > 0) {
        for (int i = 0; i < n; i++) {
            char c = (char)buf[i];
            out += (c == '\r') ? ' ' : (c == '\n' ? '\n' : ((c >= 32 && c < 127) ? c : '.'));
        }
        if (out.length() > 1400) { out += "\n...(truncated)"; break; }
    }
    f.close();
    return out.length() ? out : "(empty)";
}

// TCP 连通+时延探测（真 ICMP 要 raw socket，这里用 TCP 连接时间当 RTT，够判断通断和延迟）
static String cmdPing(const String &rest) {
    if (WiFi.status() != WL_CONNECTED) return "WiFi not connected";
    String tk[6];
    int nt = cmdSplit(rest, tk, 6);
    String host; int cnt = 4; uint16_t port = 0;   // 0=按目标自动选
    int i = 0;
    while (i < nt) {
        if ((tk[i] == "-n" || tk[i] == "/n") && i + 1 < nt) { cnt = tk[i + 1].toInt(); i += 2; continue; }
        if ((tk[i] == "-p" || tk[i] == "/p") && i + 1 < nt) { port = (uint16_t)tk[i + 1].toInt(); i += 2; continue; }
        if (!host.length()) host = tk[i];
        i++;
    }
    if (cnt < 1) cnt = 1; if (cnt > 10) cnt = 10;
    if (!host.length()) { host = "223.5.5.5"; if (!port) port = 53; }   // 不带参数：测公网 RTT
    if (!port) port = 80;

    IPAddress ip;
    bool numeric = true;
    for (int i = 0; i < (int)host.length(); i++) {
        char c = host[i];
        if (!((c >= '0' && c <= '9') || c == '.')) { numeric = false; break; }
    }
    uint32_t t0 = millis();
    if (numeric) { if (!ip.fromString(host)) return "bad ip"; }
    else if (!WiFi.hostByName(host.c_str(), ip)) return String("dns fail: ") + host;
    uint32_t dnsMs = millis() - t0;

    String out = String("Pinging ") + host + " (" + ip.toString() + ") tcp/" + port + "\n";
    int ok = 0; uint32_t mn = 0xFFFFFFFF, mx = 0, sum = 0;
    for (int i = 0; i < cnt; i++) {
        WiFiClient c;
        uint32_t s = millis();
        bool r = c.connect(ip, port, 700);
        uint32_t ms = millis() - s;
        if (r) c.stop();
        char line[64];
        if (r) {
            ok++; sum += ms; if (ms < mn) mn = ms; if (ms > mx) mx = ms;
            snprintf(line, sizeof line, "  reply  time=%ums", (unsigned)ms);
        } else snprintf(line, sizeof line, "  timeout");
        out += line;
        out += "\n";
        if (i + 1 < cnt) delay(180);
    }
    char sum2[96];
    snprintf(sum2, sizeof sum2, "%d/%d ok, loss %d%%, min/avg/max %u/%u/%u ms",
             ok, cnt, (cnt - ok) * 100 / cnt,
             ok ? (unsigned)mn : 0u, ok ? (unsigned)(sum / ok) : 0u, ok ? (unsigned)mx : 0u);
    out += sum2;
    if (!numeric) { char d[40]; snprintf(d, sizeof d, "\ndns %ums", (unsigned)dnsMs); out += d; }
    if (ok == 0) out += "\ntip: 端口可能被封，试试 -p 53 / -p 443";
    return out;
}

static String cmdExec(const String &line) {
    String cmd, rest;
    {
        int i = 0, n = (int)line.length();
        while (i < n && line[i] == ' ') i++;
        int j = i;
        while (j < n && line[j] != ' ') j++;
        cmd = line.substring(i, j); cmd.toLowerCase();
        while (j < n && line[j] == ' ') j++;
        rest = line.substring(j); rest.trim();
    }
    if (!cmd.length()) return "";

    if (cmd == "help") {
        return "dir [path]  列目录\ncd <path>   换目录 (cd .. 回上级)\n"
               "type <file> 看文本\ndel <file>  删文件\nren <a> <b> 改名\n"
               "mkdir <dir> 建目录\nip          网络状态\nping [ip] [-n 次数]\n"
               "mem         内存\nvol [0-100] 音量\nbright [0-100] 亮度\n"
               "date time   日期时间\nps          已开窗口\nreboot      重启\n"
               "cls         清屏\nexit        关闭窗口";
    }
    if (cmd == "dir" || cmd == "ls")  return cmdDir(rest);
    if (cmd == "cd") {
        if (!rest.length()) { return String("cwd ") + g_cmdCwd; }
        if (!g_card) g_card = mountCard();
        if (!g_card) return "SD not mounted";
        String p = cmdNorm(rest);
        File f = g_card->open(p);
        if (!f || !f.isDirectory()) { if (f) f.close(); return String("no such dir: ") + p; }
        f.close();
        g_cmdCwd = p;
        return "";
    }
    if (cmd == "type" || cmd == "cat") return cmdType(rest);
    if (cmd == "del" || cmd == "rm") {
        if (!rest.length()) return "usage: del <file>";
        if (!g_card) g_card = mountCard();
        if (!g_card) return "SD not mounted";
        String p = cmdNorm(rest);
        if (g_card->remove(p)) return String("deleted ") + p;
        return String("fail (read-only or missing): ") + p;
    }
    if (cmd == "ren" || cmd == "mv") {
        String tk[2];
        if (cmdSplit(rest, tk, 2) < 2) return "usage: ren <old> <new>";
        if (!g_card) g_card = mountCard();
        if (!g_card) return "SD not mounted";
        String a = cmdNorm(tk[0]), b = cmdNorm(tk[1]);
        if (g_card->rename(a, b)) return String("renamed -> ") + b;
        return "rename fail";
    }
    if (cmd == "mkdir" || cmd == "md") {
        if (!rest.length()) return "usage: mkdir <dir>";
        if (!g_card) g_card = mountCard();
        if (!g_card) return "SD not mounted";
        String p = cmdNorm(rest);
        return g_card->mkdir(p) ? (String("created ") + p) : (String("fail: ") + p);
    }
    if (cmd == "ip" || cmd == "ifconfig") {
        String o;
        o += String("ssid  ") + WiFi.SSID() + "\n";
        o += String("state ") + (WiFi.status() == WL_CONNECTED ? "online" : "down") + "  rssi " + WiFi.RSSI() + "dBm\n";
        o += String("ip    ") + WiFi.localIP().toString() + "\n";
        o += String("mask  ") + WiFi.subnetMask().toString() + "\n";
        o += String("gw    ") + WiFi.gatewayIP().toString() + "\n";
        o += String("dns   ") + WiFi.dnsIP().toString() + "\n";
        o += String("mac   ") + WiFi.macAddress() + "\n";
        o += String("ble   ") + (g_bleConnected ? "linked" : "down");
        return o;
    }
    if (cmd == "ping") return cmdPing(rest);
    if (cmd == "mem") {
        char b[128];
        snprintf(b, sizeof b, "heap  free %u  min %u  block %u\npsram free %u  block %u",
                 (unsigned)ESP.getFreeHeap(), (unsigned)ESP.getMinFreeHeap(), (unsigned)ESP.getMaxAllocHeap(),
                 (unsigned)ESP.getFreePsram(), (unsigned)ESP.getMaxAllocPsram());
        return b;
    }
    if (cmd == "vol") {
        if (rest.length()) {
            int p = rest.toInt();
            if (p < 0) p = 0; if (p > 100) p = 100;
            g_volume = p * 255 / 100;
            M5.Speaker.setVolume(spkVol());
        }
        return String("volume ") + (g_volume * 100 / 255) + "%";
    }
    if (cmd == "bright") {
        if (rest.length()) {
            int p = rest.toInt();
            if (p < 5) p = 5; if (p > 100) p = 100;
            M5.Display.setBrightness(p * 255 / 100);
        }
        return String("brightness ") + (M5.Display.getBrightness() * 100 / 255) + "%";
    }
    if (cmd == "date") return String("build date ") + __DATE__ + " (no RTC)";
    if (cmd == "time") {
        uint32_t sec = (g_baseClockSec + (millis() - g_bootMs) / 1000) % 86400;
        char b[16]; snprintf(b, sizeof b, "%02u:%02u:%02u", (unsigned)(sec / 3600), (unsigned)(sec / 60 % 60), (unsigned)(sec % 60));
        return b;
    }
    if (cmd == "ps" || cmd == "task") {
        String o = "windows:\n";
        for (int i = 1; i <= APP_CMD; i++) {
            if (!(g_openMask & appBit(i))) continue;
            o += String("  ") + CMD_APP_NAME[i];
            if (i == g_activeApp) o += "  *active";
            if (g_minMask & appBit(i)) o += "  (min)";
            o += "\n";
        }
        return o;
    }
    if (cmd == "reboot") { g_rebootAt = millis() + 1200; return "restarting..."; }
    if (cmd == "cls") { g_cmdLogN = 0; g_cmdHead = 0; return ""; }
    if (cmd == "exit") { closeApp(); return "bye"; }
    if (cmd == "echo") return rest;
    return String("bad command: ") + cmd + "  (help)";
}

static void cmdRun(const String &line) {
    cmdPush(String("C:\\>") + line);
    String o = cmdExec(line);
    if (o.length()) cmdPush(o);
    g_dirty = true;
}

static void cmdHistMove(int dir) {
    if (!g_cmdHistN) return;
    if (g_cmdHistPos < 0) g_cmdHistPos = (dir > 0) ? g_cmdHistN - 1 : -1;
    else g_cmdHistPos += (dir > 0 ? -1 : 1);
    if (g_cmdHistPos < -1) g_cmdHistPos = -1;
    if (g_cmdHistPos > g_cmdHistN - 1) g_cmdHistPos = g_cmdHistN - 1;
    g_cmdIn = (g_cmdHistPos >= 0) ? g_cmdHist[g_cmdHistPos] : String();
    g_dirty = true;
}

// Tab 补全：只补当前输入最后一个路径段
static void cmdComplete() {
    int sp = g_cmdIn.lastIndexOf(' ');
    String head = g_cmdIn.substring(0, sp + 1);
    String tok  = g_cmdIn.substring(sp + 1);
    if (!tok.length()) return;
    int sl = tok.lastIndexOf('/');
    String dirPart = (sl >= 0) ? tok.substring(0, sl + 1) : String();
    String prefix  = (sl >= 0) ? tok.substring(sl + 1) : tok;
    if (!prefix.length()) return;
    if (!g_card) g_card = mountCard();
    if (!g_card) return;
    String dp = cmdNorm(dirPart.length() ? dirPart : ".");
    File d = g_card->open(dp);
    if (!d || !d.isDirectory()) { if (d) d.close(); return; }
    String hit, cands; int n = 0; bool hitDir = false;
    for (File f = d.openNextFile(); f; f = d.openNextFile()) {
        String nm = f.name();
        int b = nm.lastIndexOf('/'); if (b >= 0) nm = nm.substring(b + 1);
        bool isDir = f.isDirectory();
        f.close();
        if (!nm.startsWith(prefix)) continue;
        n++;
        if (n == 1) { hit = nm; hitDir = isDir; }
        else { if (cands.length()) cands += "  "; cands += nm; }
    }
    d.close();
    if (n == 1) g_cmdIn = head + dirPart + hit + (hitDir ? "/" : "");
    else if (n > 1) {
        cmdPush(String("C:\\>") + g_cmdIn);
        cmdPush(cands);
    }
    g_dirty = true;
}

static void openCmd() {
    if (!(g_openMask & appBit(APP_CMD))) {
        cmdPush("StackChan XP [Version 5.1.2600]");
        cmdPush("help 看命令  Tab 补全  Ctrl+W 关闭");
    }
    appActivate(APP_CMD);
}

static void handleCmdKey(const frame_t &f) {
    bool ctrl = f.mods & MOD_CTRL;
    bool fn   = f.mods & MOD_FN;
    uint8_t k = f.key;
    if (ctrl) {
        if (k == 'w' || k == 'W') { closeApp(); return; }
        if (k == 'm' || k == 'M') { appMinimize(); return; }
        if (k == 'l' || k == 'L') { g_cmdLogN = 0; g_cmdHead = 0; g_dirty = true; return; }
        return;
    }
    if (!fn) {
        uint8_t a = coordArrow(f.coord);
        if (a == XP_UP)   { cmdHistMove(1);  return; }
        if (a == XP_DOWN) { cmdHistMove(-1); return; }
        if (a == XP_LEFT || a == XP_RIGHT) return;
    }
    switch (k) {
    case XP_ENTER: {
        String line = g_cmdIn;
        g_cmdIn = "";
        if (line.length()) {
            if (!g_cmdHistN || g_cmdHist[g_cmdHistN - 1] != line) {
                if (g_cmdHistN < 8) g_cmdHist[g_cmdHistN++] = line;
                else { for (int i = 1; i < 8; i++) g_cmdHist[i - 1] = g_cmdHist[i]; g_cmdHist[7] = line; }
            }
        }
        g_cmdHistPos = -1;
        cmdRun(line);
        break;
    }
    case XP_BKSP:
        if (g_cmdIn.length()) g_cmdIn.remove(g_cmdIn.length() - 1);
        break;
    case XP_TAB:
        cmdComplete();
        break;
    case XP_ESC:
        closeApp();
        return;
    default:
        if (k >= 0x20 && k < 0x7F && g_cmdIn.length() < 42) g_cmdIn += (char)k;
        break;
    }
    g_dirty = true;
}

static void drawCmd(int W, int H, int taskbarH) {
    int wx = 8, wy = 20, ww = W - 16, wh = H - taskbarH - 26;
    if (wh < 60) wh = 60;
    M5.Display.fillRect(wx - 1, wy - 1, ww + 2, wh + 2, rgb565(84, 120, 190));
    xpTitleBg(wx, wy, ww);
    M5.Display.setTextSize(1);
    M5.Display.setTextDatum(top_left);
    drawTextCN(wx + 6, wy + 1, "命令提示符", WHITE);

    int bx = wx + 2, by = wy + 20, bw = ww - 4, bh = wh - 22;
    M5.Display.fillRect(bx, by, bw, bh, BLACK);
    M5.Display.setClipRect(bx, by, bw, bh);
    int lineH = 9;
    int rows = bh / lineH - 1;
    if (rows < 1) rows = 1;
    int show = (g_cmdLogN < rows) ? g_cmdLogN : rows;
    M5.Display.setTextColor(rgb565(200, 230, 200));
    for (int r = 0; r < show; r++) {
        int idx = (g_cmdHead - show + r + CMD_ROWS * 2) % CMD_ROWS;
        M5.Display.drawString(g_cmdLog[idx], bx + 3, by + 2 + r * lineH);
    }
    String in = String("C:\\>") + g_cmdIn;
    int iy = by + 2 + show * lineH;
    M5.Display.drawString(in, bx + 3, iy);
    int cxp = bx + 3 + (int)M5.Display.textWidth(in);
    M5.Display.fillRect(cxp, iy, 5, 8, rgb565(200, 230, 200));
    M5.Display.clearClipRect();
}

static void drawAppWindow(int W, int H, int taskbarH) {
    if (g_activeApp == APP_NOTEPAD) drawNotepad(W, H, taskbarH);
    else if (g_activeApp == APP_ABOUT) drawAbout(W, H, taskbarH);
    else if (g_activeApp == APP_FILES) drawFiles(W, H, taskbarH);
    else if (g_activeApp == APP_TRASH) drawTrash(W, H, taskbarH);
    else if (g_activeApp == APP_NETWORK) drawNetwork(W, H, taskbarH);
    else if (g_activeApp == APP_MUSIC) drawMusic(W, H, taskbarH);
    else if (g_activeApp == APP_QQ) drawQQ(W, H, taskbarH);
    else if (g_activeApp == APP_CALC) drawCalc(W, H, taskbarH);
    else if (g_activeApp == APP_MINE) drawMine(W, H, taskbarH);
    else if (g_activeApp == APP_CMD)  drawCmd(W, H, taskbarH);
}

#define SM_HEAD 30
static void drawStartMenu(int W, int H, int taskbarH) {
    int wx = 4, wy = H - taskbarH - 200, ww = 216, wh = 200;
    // 投影 + 外框（XP 的菜单是硬边 + 右下阴影）
    M5.Display.fillRect(wx + 3, wy + 3, ww, wh, rgb565(72, 80, 94));
    M5.Display.fillRect(wx - 1, wy - 1, ww + 2, wh + 2, rgb565(18, 42, 100));
    M5.Display.fillRect(wx, wy, ww, wh, WHITE);
    // 右栏浅蓝（系统项），左侧 1px 分隔
    M5.Display.fillRect(wx + 122, wy + SM_HEAD, ww - 122, wh - SM_HEAD, rgb565(212, 230, 250));
    M5.Display.drawFastVLine(wx + 121, wy + SM_HEAD, wh - SM_HEAD, rgb565(150, 182, 222));
    // 头部：蓝渐变 + 上下高光
    hGrad(wx, wy, ww, SM_HEAD, rgb565(16, 64, 166), rgb565(78, 148, 234));
    M5.Display.drawFastHLine(wx, wy, ww, rgb565(126, 176, 244));
    M5.Display.drawFastHLine(wx, wy + SM_HEAD - 1, ww, rgb565(14, 52, 136));
    // 右上角用户头像
    int ax = wx + ww - 27, ay = wy + 4;
    M5.Display.fillRect(ax, ay, 23, 23, rgb565(242, 188, 122));
    M5.Display.drawRect(ax, ay, 23, 23, WHITE);
    M5.Display.setTextSize(1);
    M5.Display.setTextDatum(top_left);
    M5.Display.setTextColor(rgb565(126, 74, 20));
    M5.Display.drawString("S", ax + 9, ay + 8);
    M5.Display.setTextColor(WHITE);
    M5.Display.drawString("StackChan", wx + 8, wy + 8);

    int by = wy + SM_HEAD, rowH = 22;
    for (int i = 0; i < START_LEFT_N; i++) {
        bool sel = (g_startSel == i);
        if (sel) {
            hGrad(wx + 2, by + i * rowH, 118, rowH, rgb565(38, 92, 200), rgb565(86, 152, 238));
            M5.Display.drawRect(wx + 2, by + i * rowH, 118, rowH, rgb565(24, 62, 150));
        }
        drawIconGlyph(START_ICON[i], wx + 4, by + i * rowH - 2);
        drawTextCN(wx + 32, by + i * rowH + 2, START_LABEL[i], sel ? WHITE : BLACK);
    }
    for (int r = 0; r < START_RIGHT_N; r++) {
        int idx = START_LEFT_N + r;
        bool sel = (g_startSel == idx);
        int ry = by + r * rowH;
        if (sel) {
            hGrad(wx + 123, ry, ww - 125, rowH, rgb565(38, 92, 200), rgb565(86, 152, 238));
            M5.Display.drawRect(wx + 123, ry, ww - 125, rowH, rgb565(24, 62, 150));
        }
        // 小图标：我的电脑 / 重启 / 关机
        int ix = wx + 126, iy = ry + 4;
        if (r == 0) {
            M5.Display.fillRect(ix, iy, 14, 10, rgb565(200, 200, 210));
            M5.Display.fillRect(ix + 2, iy + 2, 10, 6, rgb565(30, 90, 200));
            M5.Display.fillRect(ix + 5, iy + 10, 4, 2, rgb565(160, 160, 170));
            M5.Display.drawRect(ix, iy, 14, 10, rgb565(90, 90, 100));
        } else if (r == 1) {
            M5.Display.fillCircle(ix + 7, iy + 6, 6, rgb565(60, 170, 70));
            M5.Display.fillCircle(ix + 7, iy + 6, 3, sel ? rgb565(38, 92, 200) : rgb565(212, 230, 250));
            M5.Display.fillTriangle(ix + 11, iy + 2, ix + 13, iy + 6, ix + 9, iy + 5, rgb565(60, 170, 70));
        } else {
            M5.Display.drawCircle(ix + 7, iy + 6, 5, rgb565(200, 40, 40));
            M5.Display.drawFastVLine(ix + 7, iy + 1, 5, rgb565(200, 40, 40));
        }
        drawTextCN(wx + 146, ry + 2, START_RIGHT[r], sel ? WHITE : rgb565(20, 40, 90));
    }
    // 左栏底部提示（XP 这里是“所有程序”，等做子菜单再换）
    M5.Display.drawFastHLine(wx + 4, wy + wh - 17, 114, rgb565(200, 200, 205));
    drawTextCN(wx + 6, wy + wh - 15, "Ctrl+` 关闭", rgb565(120, 120, 120));
}

static void drawDesktop() {
    int W = M5.Display.width();
    int H = M5.Display.height();
    int taskbarH = 28;
    M5.Display.startWrite();          // 几百个小图元合成一次总线的忙态，省掉反复开关销
    drawWallpaper(W, H, taskbarH);
    drawIcons(W, H, taskbarH);
    drawTaskbarBase(W, H);
    drawAppWindow(W, H, taskbarH);
    drawClock(W, H);
    drawStatusLine(W, taskbarH);
    if (g_startOpen) drawStartMenu(W, H, taskbarH);
    M5.Display.endWrite();
}

// 只重画开始菜单覆盖的那一块（打开菜单 / 上下选）
static void menuRowRect(int W, int H, int tb, int idx, int *rx, int *ry, int *rw, int *rh) {
    int wy = H - tb - MENU_H, by = wy + SM_HEAD, rowH = 22;
    if (idx < START_LEFT_N) { *rx = MENU_X + 2;   *rw = 118;      *ry = by + idx * rowH;            *rh = rowH; }
    else                    { *rx = MENU_X + 123; *rw = MENU_W - 125; *ry = by + (idx - START_LEFT_N) * rowH; *rh = rowH; }
}
static void menuRedraw(int W, int H, int tb) {
    int my = H - tb - MENU_H;
    M5.Display.startWrite();
    bool justSel = (g_menuDrawnSel >= 0 && g_menuDrawnSel != g_startSel && g_menuDrawnSel < START_LEFT_N + START_RIGHT_N);
    if (justSel) {
        // 只是选中项挪了一格：把旧的、新的两行各自重画，别动整块菜单
        int oldSel = g_menuDrawnSel;
        int idxs[2] = {oldSel, g_startSel};
        for (int k = 0; k < 2; k++) {
            int x, y, w, h;
            menuRowRect(W, H, tb, idxs[k], &x, &y, &w, &h);
            M5.Display.setClipRect(x, y, w, h);
            drawStartMenu(W, H, tb);
            M5.Display.clearClipRect();
        }
    } else {
        M5.Display.setClipRect(MENU_X - 1, my - 1, MENU_W + 2, MENU_H + 2);
        drawStartMenu(W, H, tb);
        M5.Display.clearClipRect();
    }
    g_menuDrawnSel = g_startSel;
    drawTaskbarBase(W, H);                  // 开始按键的按下态
    drawClock(W, H);
    M5.Display.endWrite();
}

// 关菜单：把压在菜单下面的壁纸/图标/窗口补回来（不整屏重画）
static void menuRestore(int W, int H, int tb) {
    int my = H - tb - MENU_H;
    int x = MENU_X - 1, y = my - 1, w = MENU_W + 2, h = MENU_H + 2;
    M5.Display.startWrite();
    M5.Display.setClipRect(x, y, w, h);
    wallBlit(x, y, w, h);
    drawIcons(W, H, tb);
    drawAppWindow(W, H, tb);
    drawStatusLine(W, tb);
    M5.Display.clearClipRect();
    drawTaskbarBase(W, H);
    drawClock(W, H);
    M5.Display.endWrite();
}

// 应用窗口裁剪区（任务栏以上整区；drawAppWindow 只画窗口，裁剪作保险）
static void clipAppWindow(int W, int H, int taskbarH) {
    M5.Display.setClipRect(0, 0, W, H - taskbarH);
}

// ---------- SD 音效播放（开关机音乐，独立于播放器） ----------
static AudioGeneratorWAV   *g_sndWav = nullptr;
static AudioFileSource     *g_sndSrc = nullptr;

// 兼容两种落盘命名：canonical（boot.wav）或原始文件名（Windows XP Startup.wav）
static const char *sndPick(const char *canon, const char *alt) {
    if (!g_card) g_card = mountCard();
    if (g_card && g_card->exists(canon)) return canon;
    if (g_card && g_card->exists(alt))   return alt;
    return canon;
}

static bool soundStart(const char *path) {
    if (!g_card) g_card = mountCard();
    if (!g_card || !g_card->exists(path)) { dbg("[snd] miss %s\n", path); return false; }
    ensureAudio();
    audioLock();
    g_sndSrc = new AudioFileSourceFS(*g_card, path);
    g_sndWav = new AudioGeneratorWAV();
    bool ok = g_sndWav->begin(g_sndSrc, g_out);
    audioUnlock();
    if (!ok) {
        dbg("[snd] begin fail %s\n", path);
        delete g_sndWav; g_sndWav = nullptr;
        g_sndSrc->close(); delete g_sndSrc; g_sndSrc = nullptr;
        return false;
    }
    dbg("[snd] play %s\n", path);
    return true;
}

// 内置音源（wav 直接在 flash 里）：卡上没文件时走这条，换台机器 / 没插卡也能响
static bool soundStartMem(const uint8_t *data, uint32_t len) {
    ensureAudio();
    audioLock();
    g_sndSrc = new AudioFileSourcePROGMEM(data, len);
    g_sndWav = new AudioGeneratorWAV();
    bool ok = g_sndWav->begin(g_sndSrc, g_out);
    audioUnlock();
    if (!ok) {
        dbg("[snd] mem begin fail %u\n", (unsigned)len);
        delete g_sndWav; g_sndWav = nullptr;
        g_sndSrc->close(); delete g_sndSrc; g_sndSrc = nullptr;
        return false;
    }
    dbg("[snd] mem play %u bytes\n", (unsigned)len);
    return true;
}

static bool soundBusy() {
    if (!g_sndWav) return false;
    audioLock();
    bool run = g_sndWav->isRunning();
    if (run) run = g_sndWav->loop();
    audioUnlock();
    return run;
}

static void soundStop() {
    audioLock();
    if (g_sndWav) { g_sndWav->stop(); delete g_sndWav; g_sndWav = nullptr; }
    if (g_sndSrc) { g_sndSrc->close(); delete g_sndSrc; g_sndSrc = nullptr; }
    audioUnlock();
}
// ---------- 开机画面（仿 XP 启动；有 /sounds/boot.wav 就放，没有退回内置四音） ----------
static void drawBootFlag(int bx, int by, int s) {
    const uint16_t cols[4] = {rgb565(232, 96, 74), rgb565(126, 190, 74),
                              rgb565(66, 140, 214), rgb565(240, 196, 64)};
    const int gap = 4, slant = s / 3, len = s - slant;
    for (int q = 0; q < 4; q++) {
        int ox = bx + (q % 2) * (s + gap), oy = by + (q / 2) * (s + gap);
        for (int r = 0; r < s; r++) {
            int dx = slant - r * slant / s;      // 逐行错位，做出斜切感
            M5.Display.drawFastHLine(ox + dx, oy + r, len, cols[q]);
        }
    }
}

// ---------- XP 关机 / 重启画面 ----------
// 蓝底 + 左上旗徽 + "Windows" + 中文状态行，照 XP 关机的排布做
static void shutdownScreen(const char *line) {
    const int W = M5.Display.width(), H = M5.Display.height();
    M5.Display.fillScreen(rgb565(6, 52, 140));
    // 顶部到中部的浅蓝渐变，模仿 XP 关机画面的光晕
    for (int y = 0; y < 90; y++) {
        int k = 90 - y;
        M5.Display.drawFastHLine(0, y, W, rgb565(6 + k / 6, 52 + k / 3, 140 + k / 2));
    }
    drawBootFlag(14, 14, 26);

    M5.Display.setTextDatum(bottom_left);
    M5.Display.setTextColor(TFT_WHITE);
    M5.Display.setTextSize(2);
    M5.Display.drawString("Windows", 16, H - 56);

    M5.Display.setTextSize(1);
    drawTextCN(16, H - 48, line, rgb565(235, 240, 250));
    drawTextCN(16, H - 24, "正在保存设置，请稍候", rgb565(178, 198, 232));
    M5.Display.setTextDatum(top_left);
}

// 放关机音；阻塞但紧循环喂解码（delay 会把缓冲喂断）
static void playShutdownSound(uint32_t capMs) {
    if (!soundStart(sndPick("/sounds/shutdown.wav", "/sounds/Windows XP Shutdown.wav"))
        && !soundStartMem(XP_SND_STOP, XP_SND_STOP_LEN)) {
        delay(900);
        return;
    }
    uint32_t t0 = millis();
    while (millis() - t0 < capMs) {
        if (!soundBusy()) break;
    }
    soundStop();
}

static void bootSplash() {
    const int W = M5.Display.width(), H = M5.Display.height();
    M5.Display.fillScreen(TFT_BLACK);
    M5.Display.setTextDatum(middle_center);

    int s = 36;
    drawBootFlag(W / 2 - s - 2, 24, s);

    M5.Display.setTextColor(TFT_WHITE);
    M5.Display.setTextSize(2);
    M5.Display.drawString("StackChan XP", W / 2, 128);
    M5.Display.setTextSize(1);
    M5.Display.setTextColor(rgb565(170, 180, 200));
    M5.Display.drawString("Edition 2002 (emulated)", W / 2, 148);
    drawTextCN(W / 2 - 40, 162, "正在启动...", rgb565(190, 200, 220));

    const int bw = 200, bh = 10, bx = (W - bw) / 2, by = 194;
    M5.Display.drawRect(bx - 2, by - 2, bw + 4, bh + 4, rgb565(90, 100, 120));
    M5.Display.fillRect(bx, by, bw, bh, rgb565(16, 18, 24));

    // 原创四音上升提示音（不用 XP 原曲）
    M5.Speaker.begin();
    M5.Speaker.setVolume(spkVol());
    const int notes[4] = {587, 784, 988, 1175};

    const int segs = 18, segW = bw / segs;
    // 三格扫光：开机音在放的时候按同样的节奏刷
    auto paintBar = [&](int pos) {
        M5.Display.fillRect(bx, by, bw, bh, rgb565(16, 18, 24));
        for (int k = 0; k < 3; k++) {
            int idx = pos - k;
            if (idx >= 0 && idx < segs)
                M5.Display.fillRect(bx + idx * segW + 1, by + 1, segW - 2, bh - 2,
                                    rgb565(90 - k * 20, 150 - k * 20, 235));
        }
    };

    if (soundStart(sndPick("/sounds/boot.wav", "/sounds/Windows XP Startup.wav"))
        || soundStartMem(XP_SND_START, XP_SND_START_LEN)) {
        // 解码必须紧循环喂：AudioGeneratorWAV 每次 loop() 只推进一小块，
        // 中间 delay 会让 M5Speaker 的 3 个缓冲（约 70ms）饿死 → 声音一顿一顿。
        // 所以绘制按时间节流，循环本身不停。
        uint32_t t0 = millis(), nextPaint = t0;
        int t = 0;
        while (millis() - t0 < 12000) {          // 4.8s 的 wav 够放完，超时兜底
            if (!soundBusy()) break;
            uint32_t now = millis();
            if (now >= nextPaint) {
                paintBar((t * 2) % (segs + 3));
                t++;
                nextPaint = now + 110;
            }
        }
        soundStop();
    } else {
        // 没有 wav 就退回内置原创四音（不用 XP 原曲）
        M5.Speaker.begin();
        M5.Speaker.setVolume(spkVol());
        const int notes[4] = {587, 784, 988, 1175};
        for (int t = 0; t < 26; t++) {
            if (t < 4) M5.Speaker.tone(notes[t], 300);
            paintBar((t * 2) % (segs + 3));
            delay(90);
        }
        M5.Speaker.stop();
    }
}

// ---------- 头部云台：SCS0009 总线舵机（UART G6=TX / G7=RX，1Mbps） ----------
// 官方 StackChan 的舵机总线：TX=G6、RX=G7，地址 1=水平、2=垂直。
// 这里只做"发呆模式"的慢速小幅动作。两个 ID 都 PING 不到就整段静默关闭，
// 不动、不报错、不影响屏幕和键盘。
#define SC_YAW_ID    1
#define SC_PITCH_ID  2
#define SC_TX_PIN    6
#define SC_RX_PIN    7
#define SC_CENTER    500           // 云台水平中位（yaw，360°舵机，读数跟随准确）
#define SC_PITCH_C   640           // 俯仰中位：实测 500 是机械下限，抬到 640 才在自由段中间
#define SC_PIT_LO    590           // 俯仰可用下界（再往下就顶死，读回不动）
#define SC_PIT_HI    692           // 俯仰可用上界
#define SC_SPEED     1000         // 速度寄存器拉满，节奏交给上位插值（scMoveTo 的 dur）

static bool g_scOk       = false;  // 总线已就绪
static bool g_scIdle     = false;  // 发呆模式开关
static bool g_scYawLive  = false;  // 该 ID 有应答
static bool g_scPitLive  = false;
static int  g_scYaw      = SC_CENTER;   // 最近下发的位置
static int  g_scPit      = SC_PITCH_C;

static uint8_t scSum(const uint8_t *p, int n) { uint8_t s = 0; while (n--) s += *p++; return (uint8_t)(~s); }

static int scPing(uint8_t id) {
    uint8_t f[6] = {0xFF, 0xFF, id, 2, 0x01, 0};
    f[5] = scSum(f + 2, 3);
    while (Serial2.available()) Serial2.read();
    Serial2.write(f, 6);
    Serial2.flush();
    uint8_t b[32]; int n = 0; uint32_t t0 = millis();
    while (millis() - t0 < 25) {
        while (Serial2.available() && n < 32) b[n++] = (uint8_t)Serial2.read();
    }
    // 关键：单线 half-duplex 总线上，自己发出去的帧会先回显一遍（常被采成 FE FE 00 FE 这种
    // 差一位的残帧），应答帧排在它后面。所以不能只认 b[0]，要在缓冲里找帧头。
    for (int i = 0; i + 5 < n; i++) {
        if (b[i] == 0xFF && b[i + 1] == 0xFF && b[i + 2] == id && b[i + 3] == 2 &&
            b[i + 4] == 0x00 && b[i + 5] == scSum(b + i + 2, 3))
            return 1;
    }
    return 0;
}

static void scWrite(uint8_t id, uint8_t addr, const uint8_t *v, int n) {
    uint8_t f[24];
    // LEN = 它后面还有几个字节 = INSTR(1) + ADDR(1) + 数据(n) + 校验(1) = n+3
    // 之前写成 n+2，帧长少 1 字节，舵机直接把整包丢掉 —— 这就是"能 PING 通但头不动"的原因。
    f[0] = 0xFF; f[1] = 0xFF; f[2] = id; f[3] = (uint8_t)(n + 3); f[4] = 0x03; f[5] = addr;
    for (int i = 0; i < n; i++) f[6 + i] = v[i];
    f[6 + n] = scSum(f + 2, n + 4);
    Serial2.write(f, (size_t)(n + 7));
    Serial2.flush();
    // 单线 half-duplex：自己发的会回显，舵机还会回一个 ACK。不读掉会堆在 RX FIFO 里。
    delay(2);
    while (Serial2.available()) Serial2.read();
}

// 读舵机寄存器（READ 指令），返回 -1 表示没拿到有效应答
static int scRead(uint8_t id, uint8_t addr) {
    uint8_t f[8] = {0xFF, 0xFF, id, 4, 0x02, addr, 2, 0};   // LEN=4: INSTR+ADDR+读长+校验；读长必须=2，否则只回一个字节
    f[7] = scSum(f + 2, 5);
    while (Serial2.available()) Serial2.read();
    Serial2.write(f, 8);
    Serial2.flush();
    uint8_t b[32]; int n = 0; uint32_t t0 = millis();
    while (millis() - t0 < 25) { while (Serial2.available() && n < 32) b[n++] = (uint8_t)Serial2.read(); }
    for (int i = 0; i + 6 < n; i++) {
        if (b[i] == 0xFF && b[i + 1] == 0xFF && b[i + 2] == id && b[i + 3] == 4)
            return ((int)b[i + 5] << 8) | (int)b[i + 6];   // 大端
    }
    Serial.printf("[rd] id=%d n=%d :", id, n);
    for (int i = 0; i < n; i++) Serial.printf(" %02X", b[i]);
    Serial.println();
    return -1;
}

static void scPos(uint8_t id, int pos) {
    if (pos < 0) pos = 0; else if (pos > 1000) pos = 1000;
    uint8_t v[2] = {(uint8_t)(pos >> 8), (uint8_t)(pos & 0xFF)};   // SCS 是大端：高字节在前
    scWrite(id, 0x2A, v, 2);            // 0x2A = 目标位置
}

static bool scInit() {
    if (g_scOk) return true;
    Serial2.begin(1000000, SERIAL_8N1, SC_RX_PIN, SC_TX_PIN);
    delay(20);
    g_scYawLive = scPing(SC_YAW_ID) != 0;
    for (int k = 0; k < 2 && !g_scYawLive; k++) g_scYawLive = scPing(SC_YAW_ID) != 0;
    g_scPitLive = scPing(SC_PITCH_ID) != 0;
    if (!g_scPitLive) g_scPitLive = scRead(SC_PITCH_ID, 0x38) >= 0;   // 俯仰 PING 经常丢包，改用"读得到位置"判在线
    dbg("[head] ping yaw=%d pitch=%d\n", (int)g_scYawLive, (int)g_scPitLive);
    if (!g_scYawLive && !g_scPitLive) { Serial2.end(); return false; }
    g_scOk = true;
    uint8_t on = 1;
    uint8_t spd[2] = {(uint8_t)(SC_SPEED >> 8), (uint8_t)(SC_SPEED & 0xFF)};   // 16 位寄存器同样大端
    if (g_scYawLive) { scWrite(SC_YAW_ID, 0x28, &on, 1); scWrite(SC_YAW_ID, 0x2C, spd, 2); }  // 0x28 扭矩
    if (g_scOk)     { scWrite(SC_PITCH_ID, 0x28, &on, 1); scWrite(SC_PITCH_ID, 0x2C, spd, 2); }  // 0x2C 速度
    return true;
}

// 总线探针：换几个波特率、几个 ID，把 RX 上收到的原始字节打出来。
// PING 不通时用它区分"线没接/没供电"（一个字节都收不到）和"波特率/地址不对"（收到乱码或别的 ID 应答）
static void scProbe() {
    // 三组接法各试一次：正常 / TX-RX 互换 / 反相。哪组能回 FF FF id 就说明线序或极性不对。
    const int txv[3] = {6, 7, 6};
    const int rxv[3] = {7, 6, 7};
    const bool inv[3] = {false, false, true};
    const char *nm[3] = {"tx6/rx7", "tx7/rx6", "tx6/rx7 inv"};
    const uint32_t bauds[2] = {1000000, 500000};
    for (int wi = 0; wi < 3; wi++) {
        for (int bi = 0; bi < 2; bi++) {
            Serial2.begin(bauds[bi], SERIAL_8N1, rxv[wi], txv[wi], inv[wi]);
            delay(30);
            for (int id = 1; id <= 2; id++) {
                uint8_t f[6] = {0xFF, 0xFF, (uint8_t)id, 2, 0x01, 0};
                f[5] = scSum(f + 2, 3);
                while (Serial2.available()) Serial2.read();
                Serial2.write(f, 6);
                Serial2.flush();
                uint32_t t0 = millis();
                uint8_t b[24]; int n = 0;
                while (millis() - t0 < 40) {
                    while (Serial2.available() && n < 24) b[n++] = (uint8_t)Serial2.read();
                }
                Serial.printf("[probe] %s baud=%u id=%d n=%d", nm[wi], (unsigned)bauds[bi], id, n);
                for (int i = 0; i < n; i++) Serial.printf(" %02X", b[i]);
                Serial.println();
            }
            Serial2.end();
        }
    }
}

struct ScMove { int y0, p0, y1, p1; uint32_t t0, dur; };
static ScMove   g_scMv = {SC_CENTER, SC_PITCH_C, SC_CENTER, SC_PITCH_C, 0, 1};
static uint8_t  g_scMode = 0;          // 0=停 1=正在转 2=歇着（等下一次挑目标）
static uint32_t g_scHoldUntil = 0;
static uint32_t g_scRetryAt   = 0;     // 发呆模式下总线掉线时的重连时刻

static int scEase(int a, int b, float t) {
    if (t <= 0.0f) return a;
    if (t >= 1.0f) return b;
    float e = t * t * (3.0f - 2.0f * t);          // smoothstep：起停都不硬
    return a + (int)((b - a) * e + ((b >= a) ? 0.5f : -0.5f));
}

static void scMoveTo(int y, int p, uint32_t dur) {
    y = constrain(y, 0, 1000);
    p = constrain(p, SC_PIT_LO, SC_PIT_HI);
    g_scMv = {g_scYaw, g_scPit, y, p, millis(), dur < 60 ? 60 : dur};
    g_scMode = 1;
    if (g_scIdle) dbg("[head] -> %d,%d in %ums (from %d,%d)\n", y, p, (unsigned)dur, g_scYaw, g_scPit);
}

// 每轮主循环调一次；内部自己节流，不写舵机时几乎不花时间
static void scTick() {
    if (!g_scOk) {
        // 屏保期间总线掉线（排线没插好/舵机没上电）：每 3s 重连一次，通了就开始发呆
        if (!g_scIdle) return;
        uint32_t now = millis();
        if ((int32_t)(now - g_scRetryAt) < 0) return;
        g_scRetryAt = now + 3000;
        if (scInit()) {
            scMoveTo(SC_CENTER, SC_PITCH_C, 900);
            dbg("[head] idle begin (late connect)\n");
        }
        return;
    }
    uint32_t now = millis();
    if (g_scMode == 1) {
        float t = (float)(now - g_scMv.t0) / (float)g_scMv.dur;
        int y = scEase(g_scMv.y0, g_scMv.y1, t);
        int p = scEase(g_scMv.p0, g_scMv.p1, t);
        if (abs(y - g_scYaw) >= 2) { g_scYaw = y; if (g_scYawLive) scPos(SC_YAW_ID, y); }
        if (abs(p - g_scPit) >= 2) { g_scPit = p; if (g_scOk) scPos(SC_PITCH_ID, p); }
        if (t >= 1.0f) {
            if (g_scIdle) {
                dbg("[head] reached %d,%d\n", g_scYaw, g_scPit);
                g_scMode = 2; g_scHoldUntil = now + 250 + random(1400);
            }
            else          { g_scMode = 0; }
        }
    } else if (g_scMode == 2) {
        if ((int32_t)(now - g_scHoldUntil) < 0) return;
        int y, p; uint32_t dur;
        if (random(100) < 20) {                   // 偶尔瞟一眼：快、偏、马上回
            int sgn = random(2) ? 1 : -1;
            y = SC_CENTER + sgn * (55 + (int)random(55));
            p = SC_PITCH_C + sgn * ((int)random(7) - 3) * 9;
            dur = 320 + random(200);
        } else {                                   // 常态：慢慢漂，幅度小，像在发呆
            y = SC_CENTER + (int)random(141) - 70;
            p = SC_PITCH_C + (int)random(81) - 40;
            dur = 1100 + random(1100);
        }
        scMoveTo(y, p, dur);
    }
}

static void scIdleBegin() {          // 屏保开始时调用
    g_scIdle = true;
    if (!scInit()) {                 // 总线没应答就先挂着，后面每 3s 重试一次
        dbg("[head] idle pending, bus down\n");
        g_scRetryAt = millis() + 3000;
        return;
    }
    scMoveTo(SC_CENTER, SC_PITCH_C, 900);   // 先回正，再开始漂
    dbg("[head] idle begin\n");
}

static void scIdleEnd() {            // 屏保结束时调用
    if (!g_scOk) return;
    g_scIdle = false;
    scMoveTo(SC_CENTER, SC_PITCH_C, 700);   // 醒来回正
    dbg("[head] idle end\n");
}

// 手动摆头（浏览器 /head?y=500&p=520&ms=600 或串口 h），用来核对舵机接得对不对
static void webHead() {
    int y = g_web.arg("y").toInt(), p = g_web.arg("p").toInt();
    uint32_t d = (uint32_t)g_web.arg("ms").toInt();
    if (!d) d = 700;
    if (!scInit()) { g_web.send(503, "text/plain", "no servo"); return; }
    scMoveTo(y, p, d);
    String o = "ok y=" + String(y) + " p=" + String(p);
    g_web.send(200, "text/plain", o);
}

// ---------- 屏幕保护：星空 ----------
#define SAVER_STARS 90
static int16_t g_stX[SAVER_STARS], g_stY[SAVER_STARS];
static uint8_t g_stSp[SAVER_STARS];

static void saverStart() {
    const int W = M5.Display.width(), H = M5.Display.height();
    g_saverOn = true;
    scIdleBegin();               // 屏保 = StackChan 发呆模式（舵机不通就什么也不做）
    M5.Display.fillScreen(TFT_BLACK);
    for (int i = 0; i < SAVER_STARS; i++) {
        g_stX[i] = random(W);
        g_stY[i] = random(H);
        g_stSp[i] = 1 + random(3);
    }
    M5.Display.setTextDatum(middle_center);
    M5.Display.setTextSize(2);
    M5.Display.setTextColor(rgb565(40, 80, 150));
    M5.Display.drawString("StackChan XP", W / 2, H / 2 - 16);
    drawTextCN(W / 2 - 48, H / 2 + 10, "按任意键继续", rgb565(80, 100, 130));
    // 屏保即"发呆模式"：头会慢慢转，偶尔瞟一眼
    if (g_scOk) drawTextCN(W / 2 - 56, H - 26, "发呆中 · 头会动", rgb565(45, 60, 80));
    // 屏保也想让人能顺手看到当前网页地址（IP 是 DHCP，会变）
    if (WiFi.status() == WL_CONNECTED) {
        String s = "http://" + WiFi.localIP().toString() + "/";
        M5.Display.setTextColor(rgb565(55, 70, 95));
        M5.Display.setTextSize(1);
        M5.Display.drawString(s.c_str(), W / 2, H / 2 + 38);
    }
    g_saverLastMs = millis();
    dbg("[saver] on\n");
}

static void saverStop() {
    if (!g_saverOn) return;
    g_saverOn = false;
    scIdleEnd();                 // 醒来把头摆回正前方
    g_forceFull = true;
    g_dirty = true;
    dbg("[saver] off\n");
}

static void saverTick() {
    uint32_t now = millis();
    if (now - g_saverLastMs < 33) return;      // ~30fps
    g_saverLastMs = now;
    const int W = M5.Display.width(), H = M5.Display.height();
    for (int i = 0; i < SAVER_STARS; i++) {
        M5.Display.drawPixel(g_stX[i], g_stY[i], TFT_BLACK);   // 擦旧像素，只画增量
        g_stY[i] += g_stSp[i];
        if (g_stY[i] >= H) { g_stY[i] = 0; g_stX[i] = random(W); }
        uint8_t sp = g_stSp[i];
        uint16_t c = sp == 1 ? rgb565(90, 90, 110)
                   : sp == 2 ? rgb565(170, 180, 200) : rgb565(240, 240, 255);
        M5.Display.drawPixel(g_stX[i], g_stY[i], c);
    }
}

// 机身 IO 扩展 M5IOE1（I2C 0x6F~0x76）：机身 5V 的总闸在它的 IO14 上（官方 BSP：
// "M5IOE1 Pin 14 必须保持开启"）。不清这步，舵机/灯条就是没电。
static uint8_t g_ioeAddr = 0;
static bool bodyBusPower() {
    if (!g_ioeAddr) {
        for (uint8_t a = 0x6F; a <= 0x76; a++) {
            uint8_t u0 = M5.In_I2C.readRegister8(a, 0x00, 100000);
            uint8_t u1 = M5.In_I2C.readRegister8(a, 0x01, 100000);
            uint8_t u2 = M5.In_I2C.readRegister8(a, 0x02, 100000);
            if (!(u0 == 0xFF && u1 == 0xFF && u2 == 0xFF)) {
                g_ioeAddr = a;
                Serial.printf("[ioe] found 0x%02X uid %02X %02X %02X\n", a, u0, u1, u2);
                break;
            }
        }
    }
    if (!g_ioeAddr) { Serial.println("[ioe] not found"); return false; }
    uint8_t dir = M5.In_I2C.readRegister8(g_ioeAddr, 0x04, 100000);
    uint8_t drv = M5.In_I2C.readRegister8(g_ioeAddr, 0x14, 100000);
    uint8_t out = M5.In_I2C.readRegister8(g_ioeAddr, 0x06, 100000);
    M5.In_I2C.writeRegister8(g_ioeAddr, 0x04, (uint8_t)(dir | (1 << 5)), 100000);   // IO14 输出
    M5.In_I2C.writeRegister8(g_ioeAddr, 0x14, (uint8_t)(drv & ~(1 << 5)), 100000);  // IO14 推挽
    M5.In_I2C.writeRegister8(g_ioeAddr, 0x06, (uint8_t)(out | (1 << 5)), 100000);   // IO14 拉高
    delay(20);
    Serial.printf("[ioe] dir %02X->%02X drv %02X->%02X out %02X->%02X in %02X\n",
                  dir, M5.In_I2C.readRegister8(g_ioeAddr, 0x04, 100000),
                  drv, M5.In_I2C.readRegister8(g_ioeAddr, 0x14, 100000),
                  out, M5.In_I2C.readRegister8(g_ioeAddr, 0x06, 100000),
                  M5.In_I2C.readRegister8(g_ioeAddr, 0x08, 100000));
    return true;
}

// 机身（舵机 + 灯条）的 5V 走 CoreS3 的 M-Bus，默认是关的：
// BOOST_EN = AW9523B(0x58) P1_7，BUS_OUT_EN = P0_1，两个都高有效；P0 要先切成推挽输出。
static void bodyPowerOn() {
    constexpr uint8_t A = 0x58;
    auto tw = [&](uint8_t reg, uint8_t bit, bool on) {
        uint8_t v = M5.In_I2C.readRegister8(A, reg, 400000);
        uint8_t w = on ? (uint8_t)(v | (1 << bit)) : (uint8_t)(v & ~(1 << bit));
        M5.In_I2C.writeRegister8(A, reg, w, 400000);
        delay(2);
        return v;
    };
    uint8_t c0 = tw(0x04, 1, false);       // P0_1 配置为输出
    uint8_t m0 = tw(0x06, 1, false);       // P0_1 退出 LED 恒流模式，走普通 GPIO
    uint8_t o0 = tw(0x02, 1, true);        // BUS_OUT_EN = 1
    uint8_t c1 = tw(0x05, 7, false);       // P1_7 配置为输出
    uint8_t o1 = tw(0x03, 7, true);        // BOOST_EN = 1
    Serial.printf("[pwr] aw9523 cfg %02X/%02X out %02X/%02X p0led %02X\n", c0, c1, o0, o1, m0);
}

void setup() {
    Serial.begin(115200);
    delay(100);
    // 在 M5.begin() 之前先摸一次舵机总线：如果这里能通、后面不通，说明是某个外设抢了 G6/G7
    Serial2.begin(1000000, SERIAL_8N1, SC_RX_PIN, SC_TX_PIN);
    delay(30);
    Serial.printf("[head] pre-begin ping yaw=%d pitch=%d\n", scPing(SC_YAW_ID), scPing(SC_PITCH_ID));
    Serial2.end();

    auto cfg = M5.config();
    M5.begin(cfg);
    bodyPowerOn();              // 打开 M-Bus 5V（舵机/灯条靠它）
    bodyBusPower();             // 再打开机身 IO 扩展的 IO14（机身 5V 总闸）
    // 开机先探一次舵机总线：摸清是"一上电就不通"还是"跑一阵才掉"
    Serial2.begin(1000000, SERIAL_8N1, SC_RX_PIN, SC_TX_PIN);
    delay(50);
    Serial.printf("[head] boot ping yaw=%d pitch=%d\n", scPing(SC_YAW_ID), scPing(SC_PITCH_ID));
    // 不手动 setRotation：板级默认即为横屏 320×240；手动转 90° 会变成竖屏。
    M5.Display.fillScreen(BLACK);
    g_bootMs = millis();
    g_lastActMs = millis();
    wallInit();                 // 壁纸拷到 PSRAM（失败则退回闪存条带）
    bootSplash();               // 仿 XP 启动画面 + 四音提示音（约 2.3s）
    g_baseClockSec = compileClockSec();

    WiFi.mode(WIFI_STA);
    WiFi.setSleep(false);   // 关 modem sleep：BLE 共存下不关会让每次收发多等 100~300ms
    WiFi.disconnect();
    webBegin();
    loadNetConf();                 // SD /net.conf：ssid / pass / auto
    if (!g_card) g_card = mountCard();
    loadSdFont();                  // SD /font/gb2312.fon：整张 GB2312，补足内置字库缺的字
    scanMp3();                     // 开机就把播放列表扫好，进播放器不再等 IO
    g_netAutoPending = g_netAuto;  // 2s 后自动拨号（等 BLE 扫起来、桌面先画出来）

    // BLE 中心链路独立任务（扫描/连接/重连），与 WiFi 共存
    xTaskCreatePinnedToCore(bleLinkTask, "bleLink", 8192, nullptr, 5, nullptr, 0);

    Serial.printf("[host] my MAC: %s  screen %dx%d\n", WiFi.macAddress().c_str(),
                  M5.Display.width(), M5.Display.height());
    Serial.println("[host] XP desktop M5 (BLE) booted");
}

void loop() {
    M5.update();
    if (g_netAutoPending && millis() > 2000) {   // 开机自动联网
        g_netAutoPending = false;
        startDial();
        dbg("[net] auto dial off boot (%s)\n", g_netUser.c_str());
    }
    pollNet();
    g_web.handleClient();

    if (g_rebootAt && (int32_t)(millis() - g_rebootAt) >= 0) {   // cmd 里 reboot：给网页/串口留出回包时间
        g_rebootAt = 0;
        dbg("[cmd] reboot\n");
        delay(80);
        ESP.restart();
    }

    if (Serial.available()) {
        char c = Serial.read();
        if (c == 'W') {   // 串口传文件：W <name> <bytes>\n，之后紧跟原始数据
            String line = Serial.readStringUntil('\n');
            line.trim();
            int sp = line.indexOf(' ');
            String nm = sp > 0 ? line.substring(0, sp) : line;
            long sz = sp > 0 ? line.substring(sp + 1).toInt() : 0;
            if (!g_card) g_card = mountCard();
            if (!g_card || !nm.length() || sz <= 0) {
                Serial.println("[up] bad args");
            } else {
                if (!g_card->exists("/sounds")) g_card->mkdir("/sounds");
                String path = nm.startsWith("/") ? nm : (String("/sounds/") + nm);   // 以 / 开头就是整条路径
                int sl = path.lastIndexOf('/');
                if (sl > 0) {
                    String dir = path.substring(0, sl);
                    if (dir.length() && !g_card->exists(dir)) g_card->mkdir(dir);
                }
                File f = g_card->open(path, FILE_WRITE);
                if (!f) { Serial.println("[up] open fail"); }
                else {
                    Serial.printf("READY %s %ld\n", path.c_str(), sz);
                    uint8_t *buf = (uint8_t *)malloc(4096);
                    long got = 0;
                    uint32_t lastRx = millis();
                    while (got < sz && buf) {
                        int n = Serial.readBytes(buf, 4096);
                        if (n <= 0) {
                            if (millis() - lastRx > 5000) break;
                            delay(5);
                            continue;
                        }
                        f.write(buf, n);
                        got += n;
                        lastRx = millis();
                        Serial.write('A');   // 逐块回执，PC 收到才发下一块，避免 CDC 丢包
                        Serial.flush();
                    }
                    f.close();
                    if (buf) free(buf);
                    Serial.printf("[up] done %ld/%ld -> %s\n", got, sz, path.c_str());
                }
            }
        }
        else if (c == 'P') {   // 串口设置某套 WiFi：P <1-3> <ssid> <pass>
            String line = Serial.readStringUntil('\n');
            line.trim();
            int s1 = line.indexOf(' '), s2 = line.indexOf(' ', s1 + 1);
            if (s1 < 0 || s2 < 0) {
                Serial.println("[net] usage: P <1-3> <ssid> <pass>");
            } else {
                int idx = line.substring(0, s1).toInt() - 1;
                String ss = line.substring(s1 + 1, s2), pw = line.substring(s2 + 1);
                if (idx < 0 || idx > 2 || !ss.length()) {
                    Serial.println("[net] bad slot");
                } else {
                    g_profSsid[idx] = ss;
                    g_profPass[idx] = pw;
                    if (idx + 1 > g_profN) g_profN = idx + 1;
                    if (idx == 0) {
                        g_netUser = ss; g_netPass = pw;
                        g_netSavedUser = ss; g_netSavedPass = pw;
                    }
                    saveNetConf();
                    Serial.printf("[net] prof%d = %s (%u chars)\n", idx + 1, ss.c_str(), (unsigned)pw.length());
                }
            }
        }
        else if (c == 't' || c == 'T') selfTest();
        else if (c == 's' || c == 'S') probeSD();
        else if (c == 'm' || c == 'M') probeMP3();
        else if (c == 'p' || c == 'P') {
            openMusic();
            audioPlay(0);
            Serial.println("[mp3] command play requested");
        }
        else if (c == 'D') {   // 串口截屏：DUMP 头 + RGB565 原始像素（PC 端转 PNG）
            const int W = M5.Display.width(), H = M5.Display.height();
            size_t bytes = (size_t)W * H * 2;
            uint8_t *buf = (uint8_t *)ps_malloc(bytes);
            if (!buf) { Serial.println("[dump] ps_malloc FAIL"); }
            else {
                M5.Display.readRect(0, 0, W, H, (uint16_t *)buf);
                Serial.printf("DUMP %d %d RGB565\n", W, H);
                size_t sent = 0;
                while (sent < bytes) {
                    size_t chunk = bytes - sent > 4096 ? 4096 : bytes - sent;
                    Serial.write(buf + sent, chunk);
                    sent += chunk;
                    delay(1);
                }
                Serial.println("\n[dupl] end");
                free(buf);
            }
        }
        else if (c == 'j') {   // 字库覆盖自检：扫播放列表文件名，列出缺字
            for (int i = 0; i < g_mp3Count; i++) {
                const String &nm = g_mp3List[i];
                String miss;
                int k = 0, n, cp;
                while ((n = utf8Decode(nm.c_str() + k, cp)) > 0 && cp) {
                    if (cp >= 0x80 && !findGlyph((uint16_t)cp)) miss += nm.substring(k, k + n);
                    k += n;
                }
                Serial.printf("[font] %d miss=%d %s\n", i, miss.length(), nm.c_str());
                if (miss.length()) Serial.printf("       missing chars: %s\n", miss.c_str());
            }
            Serial.printf("[font] total glyphs=%d\n", FONT_CN_COUNT);
        }
        else if (c == 'y' || c == 'Y') {   // 暂停/继续
            audioTogglePause();
            Serial.printf("[mp3] paused=%d track=%d elapsed=%u\n", (int)g_paused, g_mp3Index,
                          (unsigned)audioElapsedSec());
        }
        else if (c == 'N') { g_trackReq++; Serial.println("[mp3] next requested"); }
        else if (c == 'B') { g_trackReq--; Serial.println("[mp3] prev requested"); }
        else if (c == 'f' || c == 'F') {
            openFiles();
            Serial.printf("[files] app=%d count=%d dir=%s\n", g_activeApp, g_fileCount, g_curDir.c_str());
            for (int i = 0; i < g_fileCount; i++)
                Serial.printf("  [%d] %s dir=%d\n", i, g_fileName[i].c_str(), g_fileDir[i]);
        }
        else if (c == 'n' || c == 'N') {
            g_netAutoPending = false;
            openNetwork();
            startDial();
            Serial.println("[net] dial started");
        }
        else if (c == 'z' || c == 'Z') {   // 网络状态
            Serial.printf("[net] state=%d msg=%s ip=%s rssi=%d auto=%d retry=%d\n",
                          g_netState, g_netMsg.c_str(),
                          WiFi.status() == WL_CONNECTED ? WiFi.localIP().toString().c_str() : "-",
                          WiFi.RSSI(), (int)g_netAuto, (int)g_netRetry);
        }
        else if (c == 'L') {               // 模拟掉线，测自动重连
            Serial.println("[net] simulate link loss");
            WiFi.disconnect(false, false);
        }
        else if (c == 'A') {               // 切换自动联网开关并落盘
            g_netAuto = !g_netAuto;
            saveNetConf();
            Serial.printf("[net] auto=%d\n", (int)g_netAuto);
        }
        else if (c == 'r' || c == 'R') {
            openTrash();
            Serial.printf("[trash] app=%d count=%d\n", g_activeApp, g_trashCount);
            for (int i = 0; i < g_trashCount; i++)
                Serial.printf("  [%d] %s <= %s\n", i, g_trashName[i].c_str(), g_trashOrig[i].c_str());
        }
        else if (c == 'x' || c == 'X') {   // 测试：删根目录第一个文件到回收站
            openFiles();
            int pick = -1;
            for (int i = 0; i < g_fileCount; i++)
                if (!g_fileDir[i] && g_fileName[i] != "..") { pick = i; break; }
            if (pick >= 0) { g_fileSel = pick; filesDelete(); Serial.printf("[del] picked %s\n", g_fileName[pick].c_str()); }
            else Serial.println("[del] no file at root");
            openTrash();
            Serial.printf("[trash] count=%d\n", g_trashCount);
            for (int i = 0; i < g_trashCount; i++)
                Serial.printf("  [%d] %s <= %s\n", i, g_trashName[i].c_str(), g_trashOrig[i].c_str());
        }
        else if (c == 'u' || c == 'U') {   // 测试：还原回收站第一项
            openTrash();
            if (g_trashCount > 0) { g_trashSel = 0; trashRestore(); }
            Serial.printf("[restore] trash count=%d\n", g_trashCount);
        }
        else if (c == 'h' || c == 'H') {   // 资源占用诊断
            Serial.printf("[heap] internal free=%u min=%u largest=%u\n",
                ESP.getFreeHeap(), ESP.getMinFreeHeap(), ESP.getMaxAllocHeap());
            Serial.printf("[psram] size=%u free=%u\n", ESP.getPsramSize(), ESP.getFreePsram());
            Serial.printf("[flash] sketch=%u free=%u\n", ESP.getSketchSize(), ESP.getFreeSketchSpace());
        }
        else if (c == 'w' || c == 'W') {   // 测试：向本机 webhook 发一条 POST
            if (WiFi.status() != WL_CONNECTED) { Serial.println("[qq] not connected, dial first (n)"); }
            else {
                HTTPClient http;
                http.begin("http://192.168.4.2:8080/qq");
                http.setTimeout(5000);
                http.addHeader("Content-Type", "text/plain");
                int code = http.POST("hello from chan");
                Serial.printf("[qq] POST code=%d resp=%s\n", code, http.getString().c_str());
                http.end();
            }
        }
        else if (c == 'q' || c == 'Q') {   // 测试：QQ 打开->聊天->输入->发送默认短语
            openQQ();  Serial.printf("[qq] stage=%d\n", g_qqStage);
            qqEnter(); Serial.printf("[qq] stage=%d focus=%d\n", g_qqStage, g_qqFocus);
            qqEnter(); Serial.printf("[qq] stage=%d\n", g_qqStage);
            qqSend();
        }
        else if (c == 'i' || c == 'I') {   // 板载收件箱 + 访问地址
            Serial.printf("[web] url=http://%s/  mdns=http://chan.local/  n=%d\n",
                WiFi.localIP().toString().c_str(), g_qqInboxCount);
            for (int i = 0; i < g_qqInboxCount; i++) Serial.printf("  [%d] %s\n", i, inboxLine(i).c_str());
        }
        else if (c == 'v' || c == 'V') {   // 最小化当前
            appMinimize();
            Serial.printf("[win] min app=%d open=0x%04X min=0x%04X\n", g_activeApp, g_openMask, g_minMask);
        }
        else if (c == 'b' || c == 'B') {   // 切换下一个已打开
            appCycle(1);
            Serial.printf("[win] cycle app=%d open=0x%04X min=0x%04X\n", g_activeApp, g_openMask, g_minMask);
        }
        else if (c == 'o' || c == 'O') {
            Serial.printf("[win] app=%d open=0x%04X min=0x%04X camFrames=%u\n", g_activeApp, g_openMask, g_minMask, g_camFrames);
        }
        else if (c == 'k' || c == 'K') {   // 进 QQ 聊天窗（对话流）
            openQQ(); qqEnter();
            Serial.printf("[qq] stage=%d inbox=%d\n", g_qqStage, g_qqInboxCount);
        }
        else if (c == 'c' || c == 'C') {   // 进视频预览（摄像头）
            openQQ(); g_qqStage = 1; g_qqFocus = 1; qqEnter();
            Serial.printf("[qq] stage=%d camOk=%d\n", g_qqStage, g_camOk);
        }
        else if (c == '1') {   // 试放开机音
            Serial.printf("[snd] boot start=%d\n", (int)(soundStart(sndPick("/sounds/boot.wav", "/sounds/Windows XP Startup.wav")) || soundStartMem(XP_SND_START, XP_SND_START_LEN)));
        }
        else if (c == '2') {   // 试放关机音
            Serial.printf("[snd] shutdown start=%d\n", (int)(soundStart(sndPick("/sounds/shutdown.wav", "/sounds/Windows XP Shutdown.wav")) || soundStartMem(XP_SND_STOP, XP_SND_STOP_LEN)));
        }
        else if (c == '3') { soundStop(); Serial.println("[snd] stopped"); }
        else if (c == 'l') {   // 内置音源自测（不看卡，直接播 flash 里的 XP 开关机音）
            uint32_t t0 = millis();
            Serial.printf("[snd] mem start=%d\n", (int)soundStartMem(XP_SND_START, XP_SND_START_LEN));
            while (soundBusy() && millis() - t0 < 12000) {}
            soundStop();
            Serial.printf("[snd] mem start done %lums\n", (unsigned long)(millis() - t0));
            t0 = millis();
            Serial.printf("[snd] mem stop=%d\n", (int)soundStartMem(XP_SND_STOP, XP_SND_STOP_LEN));
            while (soundBusy() && millis() - t0 < 9000) {}
            soundStop();
            Serial.printf("[snd] mem stop done %lums\n", (unsigned long)(millis() - t0));
        }
        else if (c == '4') {   // 列 /sounds
            if (!g_card) g_card = mountCard();
            if (g_card && g_card->exists("/sounds")) {
                File d = g_card->open("/sounds");
                for (File f = d.openNextFile(); f; f = d.openNextFile()) {
                    Serial.printf("  [snd] %s %u\n", f.name(), (unsigned)f.size());
                    f.close();
                }
                d.close();
            } else Serial.println("[snd] /sounds missing");
        }
        else if (c == '5') {               // 头部云台自测：PING + 左右各摆一次 + 回正
            bool ok = scInit();
            Serial.printf("[head] init=%d yawLive=%d pitchLive=%d at=%d,%d\n",
                          (int)ok, (int)g_scYawLive, (int)g_scPitLive, g_scYaw, g_scPit);
            if (ok) { scMoveTo(SC_CENTER + 90, SC_PITCH_C + 20, 900); Serial.println("[head] -> +90/+20"); }
        }
        else if (c == '6') {               // 头部回正
            if (g_scOk) { scMoveTo(SC_CENTER, SC_PITCH_C, 700); Serial.println("[head] -> center"); }
            else Serial.println("[head] not ready");
        }
        else if (c == '*') {               // 逐位找舵机供电：AW9523 与 M5IOE1 每个输出位翻一次，边翻边 PING
            constexpr uint8_t A = 0x58;
            uint8_t p0 = M5.In_I2C.readRegister8(A, 0x02, 400000);
            uint8_t p1 = M5.In_I2C.readRegister8(A, 0x03, 400000);
            Serial2.begin(1000000, SERIAL_8N1, SC_RX_PIN, SC_TX_PIN);
            delay(20);
            Serial.printf("[hunt] start aw9523 P0=%02X P1=%02X ioe=%02X\n", p0, p1, g_ioeAddr);
            for (int reg = 0; reg < 2; reg++) {
                for (int bit = 0; bit < 8; bit++) {
                    uint8_t base = (reg == 0) ? p0 : p1;
                    uint8_t v = base ^ (uint8_t)(1 << bit);
                    M5.In_I2C.writeRegister8(A, reg == 0 ? 0x02 : 0x03, v, 400000);
                    delay(350);
                    int ok = scPing(SC_YAW_ID);
                    Serial.printf("[hunt] P%d_%d=%d ping=%d\n", reg, bit, (v >> bit) & 1, ok);
                    M5.In_I2C.writeRegister8(A, reg == 0 ? 0x02 : 0x03, base, 400000);
                    delay(120);
                }
            }
            if (g_ioeAddr) {
                uint8_t o = M5.In_I2C.readRegister8(g_ioeAddr, 0x06, 100000);
                for (int bit = 0; bit < 8; bit++) {
                    uint8_t v = o ^ (uint8_t)(1 << bit);
                    M5.In_I2C.writeRegister8(g_ioeAddr, 0x06, v, 100000);
                    delay(350);
                    int ok = scPing(SC_YAW_ID);
                    Serial.printf("[hunt] ioe_hi bit%d=%d ping=%d\n", bit, (v >> bit) & 1, ok);
                    M5.In_I2C.writeRegister8(g_ioeAddr, 0x06, o, 100000);
                    delay(120);
                }
            }
            Serial.println("[hunt] done");
        }
        else if (c == '~') {               // 连续 PING 30 轮：验证 scPing 的帧头扫描在回显干扰下是否稳定
            Serial2.begin(1000000, SERIAL_8N1, SC_RX_PIN, SC_TX_PIN);
            delay(20);
            int okY = 0, okP = 0;
            for (int k = 0; k < 30; k++) {
                okY += scPing(SC_YAW_ID);
                okP += scPing(SC_PITCH_ID);
            }
            Serial.printf("[ping~] 30 rounds: yaw=%d pitch=%d\n", okY, okP);
        }
        else if (c == '=') {               // 舵机电源负载对照：读电池电流，5V 母线开/关各一次
            constexpr uint8_t A = 0x58;
            uint8_t v = M5.In_I2C.readRegister8(A, 0x03, 400000);
            delay(300);
            Serial.printf("[load] rail ON  bat=%dmV cur=%dmA\n",
                          (int)M5.Power.getBatteryVoltage(), (int)M5.Power.getBatteryCurrent());
            M5.In_I2C.writeRegister8(A, 0x03, (uint8_t)(v & ~0x80), 400000);
            delay(1500);
            Serial.printf("[load] rail OFF bat=%dmV cur=%dmA\n",
                          (int)M5.Power.getBatteryVoltage(), (int)M5.Power.getBatteryCurrent());
            M5.In_I2C.writeRegister8(A, 0x03, (uint8_t)(v | 0x80), 400000);
            delay(1500);
            Serial.printf("[load] rail ON  bat=%dmV cur=%dmA\n",
                          (int)M5.Power.getBatteryVoltage(), (int)M5.Power.getBatteryCurrent());
        }
        else if (c == ']') {               // 俯仰行程扫描：一步一步往上下走，读回真实位置，找机械限位
            for (int v = 900; v >= 400; v -= 50) {
                scPos(SC_PITCH_ID, v); delay(700);
                int r = scRead(SC_PITCH_ID, 0x38);
                Serial.printf("[sweep] cmd=%d read=%d\n", v, r);
            }
            scPos(SC_PITCH_ID, 600);
        }
        else if (c == '+') {               // 单测俯仰舵机：相对±60，读回验证
            int r0 = scRead(SC_PITCH_ID, 0x38);
            Serial.printf("[pt] base=%d\n", r0);
            if (r0 < 0) r0 = 500;
            scPos(SC_PITCH_ID, r0 + 60); delay(1600);
            Serial.printf("[pt] +60 -> %d\n", scRead(SC_PITCH_ID, 0x38));
            scPos(SC_PITCH_ID, r0 - 60); delay(1600);
            Serial.printf("[pt] -60 -> %d\n", scRead(SC_PITCH_ID, 0x38));
            scPos(SC_PITCH_ID, r0); delay(1200);
            Serial.printf("[pt] back -> %d\n", scRead(SC_PITCH_ID, 0x38));
        }
        else if (c == '?') {               // 只读当前位置（yaw/pitch），用来盯着发呆时到底动没动
            int y = scRead(SC_YAW_ID, 0x38), p = scRead(SC_PITCH_ID, 0x38);
            Serial.printf("[pos] yaw=%d pitch=%d\n", y, p);
        }
        else if (c == '#') {               // 读写对照：读当前位置 → 下发新位置 → 再读，确认舵机真的动
            bool ok = scInit();
            Serial.printf("[chk] init=%d yawLive=%d pitchLive=%d\n", (int)ok, (int)g_scYawLive, (int)g_scPitLive);
            int y0 = scRead(SC_YAW_ID, 0x38), p0 = scRead(SC_PITCH_ID, 0x38);
            Serial.printf("[chk] before  yaw=%d pitch=%d\n", y0, p0);
            scPos(SC_YAW_ID, 620); scPos(SC_PITCH_ID, 460);
            g_scYaw = 620; g_scPit = 460;
            delay(1300);
            int y1 = scRead(SC_YAW_ID, 0x38), p1 = scRead(SC_PITCH_ID, 0x38);
            Serial.printf("[chk] after 620/460 yaw=%d pitch=%d\n", y1, p1);
            scPos(SC_YAW_ID, 400); scPos(SC_PITCH_ID, 560);
            g_scYaw = 400; g_scPit = 560;
            delay(1300);
            int y2 = scRead(SC_YAW_ID, 0x38), p2 = scRead(SC_PITCH_ID, 0x38);
            Serial.printf("[chk] after 400/560 yaw=%d pitch=%d\n", y2, p2);
        }
        else if (c == '!') {               // 舵机电源重置：BOOST_EN 断电 600ms 再上电，然后重新 PING
            constexpr uint8_t A = 0x58;
            uint8_t v = M5.In_I2C.readRegister8(A, 0x03, 400000);
            Serial.printf("[pwr] boost off (P1 was %02X)\n", v);
            M5.In_I2C.writeRegister8(A, 0x03, (uint8_t)(v & ~0x80), 400000);
            delay(600);
            v = M5.In_I2C.readRegister8(A, 0x03, 400000);
            M5.In_I2C.writeRegister8(A, 0x03, (uint8_t)(v | 0x80), 400000);
            Serial.printf("[pwr] boost on (P1 now %02X), wait 900ms\n",
                          M5.In_I2C.readRegister8(A, 0x03, 400000));
            delay(900);
            // 再断一次机身 5V 总闸（M5IOE1 IO14），给舵机一次真正的冷启动
            if (g_ioeAddr) {
                uint8_t out = M5.In_I2C.readRegister8(g_ioeAddr, 0x06, 100000);
                M5.In_I2C.writeRegister8(g_ioeAddr, 0x06, (uint8_t)(out & ~(1 << 5)), 100000);
                Serial.printf("[pwr] ioe14 off (was %02X)\n", out);
                delay(700);
                M5.In_I2C.writeRegister8(g_ioeAddr, 0x06, (uint8_t)(out | (1 << 5)), 100000);
                Serial.printf("[pwr] ioe14 on -> %02X in=%02X\n",
                              M5.In_I2C.readRegister8(g_ioeAddr, 0x06, 100000),
                              M5.In_I2C.readRegister8(g_ioeAddr, 0x08, 100000));
                delay(1200);
            }
            g_scOk = false;
            bool ok = scInit();
            Serial.printf("[head] after power cycle init=%d yaw=%d pitch=%d\n",
                          (int)ok, (int)g_scYawLive, (int)g_scPitLive);
        }
        else if (c == '7') {               // 扫一遍 2.4G，把看到的 SSID/信号打到串口
            unsigned long t0 = millis();
            netScan();
            Serial.printf("[net] scan done in %lu ms, status=%d (%s) ssid=%s\n",
                          (unsigned long)(millis() - t0), (int)WiFi.status(),
                          wifiWhy(WiFi.status()), g_netUser.c_str());
        }
        else if (c == '8') {               // 舵机总线探针：多波特率 × 多 ID，打原始字节
            g_scOk = false;
            scProbe();
            Serial.println("[probe] done");
        }
        else if (c == '%') {               // 引脚扫描：换几组引脚找舵机总线（机身丝印写的是 UART PORT.C）
            struct { int tx, rx; const char *nm; } pins[] = {
                {6, 7, "G6/G7"}, {17, 18, "G17/G18"}, {18, 17, "G18/G17"},
                {1, 2, "G1/G2"}, {2, 1, "G2/G1"}, {8, 9, "G8/G9"},
            };
            for (auto &p : pins) {
                Serial2.begin(1000000, SERIAL_8N1, p.rx, p.tx);
                delay(40);
                for (int id = 1; id <= 2; id++) {
                    uint8_t f[6] = {0xFF, 0xFF, (uint8_t)id, 2, 1, 0};
                    f[5] = scSum(f + 2, 3);
                    while (Serial2.available()) Serial2.read();
                    Serial2.write(f, 6);
                    Serial2.flush();
                    uint32_t t0 = millis();
                    uint8_t b[24]; int n = 0;
                    while (millis() - t0 < 60) {
                        while (Serial2.available() && n < 24) b[n++] = (uint8_t)Serial2.read();
                    }
                    Serial.printf("[probe3] %s tx=%d rx=%d id=%d n=%d", p.nm, p.tx, p.rx, id, n);
                    for (int i = 0; i < n; i++) Serial.printf(" %02X", b[i]);
                    Serial.println();
                    delay(15);
                }
                Serial2.end();
                delay(15);
            }
        }
        else if (c == '&') {               // 对照实验：PING / READ / 只收不发，看线上到底有没有外部数据
            for (int kind = 0; kind < 3; kind++) {
                Serial2.begin(1000000, SERIAL_8N1, SC_RX_PIN, SC_TX_PIN);
                delay(40);
                uint8_t f[8];
                int flen = 0;
                if (kind == 0) {                       // PING
                    f[0] = 0xFF; f[1] = 0xFF; f[2] = 1; f[3] = 2; f[4] = 1;
                    f[5] = scSum(f + 2, 3);
                    flen = 6;
                } else if (kind == 1) {                // READ 0x38 (位置) 2 字节
                    f[0] = 0xFF; f[1] = 0xFF; f[2] = 1; f[3] = 4; f[4] = 2; f[5] = 0x38; f[6] = 2;
                    f[7] = scSum(f + 2, 5);
                    flen = 8;
                }
                while (Serial2.available()) Serial2.read();
                if (flen) { Serial2.write(f, flen); Serial2.flush(); }
                uint32_t t0 = millis();
                uint8_t b[32]; int n = 0;
                while (millis() - t0 < 200) {
                    while (Serial2.available() && n < 32) b[n++] = (uint8_t)Serial2.read();
                }
                int lvl = gpio_get_level((gpio_num_t)SC_RX_PIN);
                Serial.printf("[cap] %s n=%d lvl=%d :", kind == 0 ? "ping" : (kind == 1 ? "read0x38" : "silent"), n, lvl);
                for (int i = 0; i < n; i++) Serial.printf(" %02X", b[i]);
                Serial.println();
                Serial2.end();
                delay(20);
            }
        }
        else if (c == '$') {               // 宽谱探针：多波特率 × 多地址，长窗口，逐字节打
            const uint32_t bs[6] = {1000000, 500000, 250000, 115200, 57600, 38400};
            const int ids[4] = {1, 2, 0xFE, 0};
            for (int bi = 0; bi < 6; bi++) {
                Serial2.begin(bs[bi], SERIAL_8N1, SC_RX_PIN, SC_TX_PIN);
                delay(50);
                for (int ii = 0; ii < 4; ii++) {
                    int id = ids[ii];
                    if (id == 0) continue;
                    uint8_t f[6] = {0xFF, 0xFF, (uint8_t)id, 2, 1, 0};
                    f[5] = scSum(f + 2, 3);
                    while (Serial2.available()) Serial2.read();
                    Serial2.write(f, 6);
                    Serial2.flush();
                    uint32_t t0 = millis();
                    uint8_t b[32]; int n = 0;
                    while (millis() - t0 < 150) {
                        while (Serial2.available() && n < 32) b[n++] = (uint8_t)Serial2.read();
                    }
                    Serial.printf("[probe2] baud=%u id=%02X n=%d", (unsigned)bs[bi], id, n);
                    for (int i = 0; i < n; i++) Serial.printf(" %02X", b[i]);
                    Serial.println();
                    delay(20);
                }
                Serial2.end();
                delay(20);
            }
        }
        else if (c == '@') {               // 电平探针：舵机 RX 线是空闲高、被拉低，还是悬空
            pinMode(7, INPUT_PULLUP);
            delay(5);
            int hi = 0;
            for (int i = 0; i < 20; i++) { hi += digitalRead(7); delay(1); }
            pinMode(7, INPUT);
            delay(5);
            int fl = 0;
            for (int i = 0; i < 20; i++) { fl += digitalRead(7); delay(1); }
            Serial.printf("[pin] GPIO7 pullup high=%d/20 float high=%d/20\n", hi, fl);
            pinMode(6, INPUT);
            Serial.printf("[pin] GPIO6 (TX 侧) level=%d\n", digitalRead(6));
        }
        else if (c == 'E') {               // 调试：把内置默认网络补成第 2 套并试连（排查"换了地方连不上"）
            if (!g_profSsid[1].length()) {
                g_profSsid[1] = WIFI_SSID_DEFAULT;
                g_profPass[1] = WIFI_PASS_DEFAULT;
                g_profN = 2;
                saveNetConf();                     // 先把当前这套（第 1 套）连同新的第 2 套一起写盘
                Serial.printf("[net] prof2 added: %s\n", g_profSsid[1].c_str());
            }
            g_netUser = g_profSsid[1];
            g_netPass = g_profPass[1];
            Serial.printf("[net] dial profile2 %s\n", g_netUser.c_str());
            WiFi.disconnect(true, false);          // 正在重连时不允许改配置，先断开
            delay(400);
            g_netState = NET_IDLE;
            startDial();
        }
        else if (c == '0') {               // 电源探针：AW9523 寄存器 + 电池/USB 状态
            const uint8_t A = 0x58;
            Serial.print("[pwr] regs");
            for (uint8_t r = 0; r <= 0x07; r++)
                Serial.printf(" %02X=%02X", r, M5.In_I2C.readRegister8(A, r, 400000));
            Serial.println();
            Serial.printf("[pwr] bat=%dmV usb=%d charging=%d\n", M5.Power.getBatteryVoltage(),
                          (int)M5.Power.isCharging(), (int)M5.Power.isCharging());
            for (uint8_t r = 0; r <= 0x02; r++)
                Serial.printf(" axp%02X=%02X", r, M5.In_I2C.readRegister8(0x34, r, 400000));
            Serial.println();
            bodyPowerOn();
            Serial.print("[pwr] after");
            for (uint8_t r = 0x02; r <= 0x07; r++)
                Serial.printf(" %02X=%02X", r, M5.In_I2C.readRegister8(A, r, 400000));
            Serial.println();
        }
        else if (c == 'e') {               // 屏幕保护手动开关（测试用）
            if (g_saverOn) saverStop(); else saverStart();
            Serial.printf("[saver] on=%d idle=%us\n", (int)g_saverOn,
                          (unsigned)((millis() - g_lastActMs) / 1000));
        }
        else if (c == 'd') {               // 命令提示符自测：跑一串命令，把输出打到串口
            openCmd();
            const char *cs[] = {"ip", "dir /", "type /net.conf", "cd /mp3", "dir", "mem", "ping -n 2"};
            for (unsigned i = 0; i < sizeof(cs) / sizeof(cs[0]); i++) {
                String o = cmdExec(cs[i]);
                Serial.printf("[cmd] C:\\>%s\n%s\n", cs[i], o.c_str());
            }
        }
        else if (c == 'g' || c == 'G') {   // 开始菜单开合
            startToggle();
            Serial.printf("[start] open=%d sel=%d\n", g_startOpen, g_startSel);
        }
        else if (c == 'a' || c == 'A') {   // 计算器自测 12+34
            openCalc();
            calcKey('1'); calcKey('2'); calcKey('+'); calcKey('3'); calcKey('4'); calcKey(XP_ENTER);
            Serial.printf("[calc] 12+34=%s err=%d\n", g_calcDisp.c_str(), g_calcErr);
            calcKey('C'); calcKey('9'); calcKey('/'); calcKey('0'); calcKey(XP_ENTER);
            Serial.printf("[calc] 9/0=%s err=%d\n", g_calcDisp.c_str(), g_calcErr);
        }
        else if (c == '9') {               // 扫雷：开一局并自动点一格，打印盘面统计
            openMine();
            mineAct();
            int mines = 0, opened = 0, flags = 0;
            for (int i = 0; i < MW * MH; i++) { mines += g_mMine[i]; opened += g_mOpen[i]; flags += g_mFlag[i]; }
            Serial.printf("[mine] placed=%d mines=%d opened=%d flags=%d dead=%d win=%d\n",
                          (int)g_mPlaced, mines, opened, flags, (int)g_mDead, (int)g_mWin);
            for (int y = 0; y < MH; y++) {
                char line[MW + 1];
                for (int x = 0; x < MW; x++) {
                    int i = y * MW + x;
                    line[x] = g_mOpen[i] ? (g_mCnt[i] ? (char)('0' + g_mCnt[i]) : '.')
                            : g_mFlag[i] ? 'F' : g_mMine[i] ? '*' : '#';
                }
                line[MW] = 0;
                Serial.printf("[mine] %s\n", line);
            }
        }
    }

    while (true) {
        portENTER_CRITICAL(&g_qMux);
        if (g_qHead == g_qTail) { portEXIT_CRITICAL(&g_qMux); break; }
        frame_t f = g_queue[g_qHead];
        g_qHead = (uint8_t)((g_qHead + 1) % QUEUE_LEN);
        portEXIT_CRITICAL(&g_qMux);

        if (f.type == FRAME_KEY) {
            handleKey(f);
            g_keyThisFrame = true;
            g_musicPartial = false;   // 有按键则音乐走整窗刷新
            dbg("[key] seq=%u app=%d mods=0x%02X key=0x%02X state=%s coord=%d,%d raw=0x%02X\n",
                f.seq, g_activeApp, f.mods, f.key, f.state ? "DOWN" : "UP",
                f.coord >> 4, f.coord & 0x0F, f.raw);
            if (f.state == 1) {
                dbg("[caret] cursor=%d len=%u\n", g_cursor, g_text.length());
            }
        } else if (f.type == FRAME_HEARTBEAT) {
            // 心跳仅用于链路保活判断，不刷屏
        }
    }

    // 时钟跳秒（单独触发，仅刷时钟层）
    // 注意：任务栏只显示时:分，秒变了没必要重画——每秒填一遍蓝底再画字，
    // 屏幕上就是时钟那一格在闪。所以按"分钟"变化才算需要重画。
    int sec = (millis() - g_bootMs) / 1000;
    static int s_lastMin = -1;
    int nowMin = sec / 60;
    bool clockTick = (nowMin != s_lastMin);
    s_lastMin = nowMin;
    g_lastSec = sec;

    // 播放器播放中定时刷新动态区（无按键时仅刷频谱+进度）
    if (g_activeApp == APP_MUSIC && g_mp3Playing && millis() - g_lastMusicRefresh > 350) {
        g_lastMusicRefresh = millis();
        g_dirty = true;
        if (!g_keyThisFrame) g_musicPartial = true;
    }

    // 扫雷进行中：计时器每 500ms 走一格（只刷标题栏那几十像素，不重画盘面）
    if (g_activeApp == APP_MINE && !g_mDead && !g_mWin && millis() - g_lastMineRefresh > 500) {
        g_lastMineRefresh = millis();
        g_dirty = true;
        if (!g_keyThisFrame) g_minePartial = true;
    }

    // 状态行到期需整屏清除一次
    static bool s_statusWasActive = false;
    bool statusActive = (g_statusMsg.length() && millis() < g_statusUntil);
    if (s_statusWasActive && !statusActive) g_forceFull = true;
    s_statusWasActive = statusActive;

    // 屏幕保护：60s 无按键进入；摄像头预览与息屏状态下不触发
    if (!g_powerOff) {
        bool camLive = (g_activeApp == APP_QQ && g_qqStage == 2);
        if (g_saverOn) saverTick();
        else if (!camLive && millis() - g_lastActMs > SAVER_IDLE_MS) saverStart();
    }

    // 头部云台：发呆模式的插值动作，任何时候都要推进（屏保关掉后还有回正那一下）
    scTick();

    bool structural = (g_activeApp != g_lastDrawnApp) ||
                      (g_focusIcon != g_lastDrawnFocus) || g_forceFull;

    if (!g_powerOff && !g_saverOn && (structural || g_dirty || clockTick || g_menuDirty || g_menuRestore)) {
        uint32_t t0 = millis();
        int W = M5.Display.width(), H = M5.Display.height(), tb = 28;
        const char *path = "clock";
        if (structural) {
            g_menuDirty = false; g_menuRestore = false;
            path = "full";
            drawDesktop();                          // 整屏：切应用/切焦点/强刷
        } else if (g_menuRestore) {
            g_menuRestore = false; g_menuDirty = false;
            path = "menu-restore";
            menuRestore(W, H, tb);                  // 只补菜单那块，不重推壁纸
        } else if (g_menuDirty) {
            g_menuDirty = false;
            if (g_startOpen) { path = "menu"; menuRedraw(W, H, tb); }  // 选中项移动：只刷菜单
            else             { path = "-";    drawClock(W, H); }
        } else if (g_activeApp == APP_DESKTOP) {
            // 桌面上：只有真变化才整屏重画；单纯跳秒只刷时钟格，
            // 否则每秒 pushImage 一遍壁纸，屏幕会一秒闪一次。
            if (g_dirty) { path = "full"; drawDesktop(); }
            else         { path = "clock"; drawClock(W, H); }
        } else if (g_dirty) {
            if (g_musicPartial && g_activeApp == APP_MUSIC) {
                path = "music";
                drawMusicMeters(W, H, tb);          // 仅频谱+进度
                drawClock(W, H);
            } else if (g_minePartial && g_activeApp == APP_MINE) {
                path = "mine-timer";
                drawMineInfo(16, 24, W - 32);
                drawClock(W, H);
            } else {
                path = "win";
                clipAppWindow(W, H, tb);            // 仅应用窗口，不刷背景
                drawAppWindow(W, H, tb);
                M5.Display.clearClipRect();
                drawClock(W, H);
                if (statusActive) drawStatusLine(W, tb);
            }
        } else {
            drawClock(W, H);                        // 仅时钟跳秒
        }
        g_drawMs = millis() - t0;
        if (path[0] != 'c') dbg("[paint] %s %lums\n", path, (unsigned long)g_drawMs);
        g_lastDrawnApp = g_activeApp;
        g_lastDrawnFocus = g_focusIcon;
        g_forceFull = false;
        g_musicPartial = false;
        g_minePartial = false;
        g_dirty = false;
    }
    g_keyThisFrame = false;

    // 视频预览：独立 ~10fps 抓帧直绘（最小化/离开即停）
    if (!g_powerOff && !g_saverOn && g_activeApp == APP_QQ && g_qqStage == 2) cameraTick();

    if (millis() - g_lastAliveMs > 1000) {
        g_lastAliveMs = millis();
        dbg("[alive] rx=%u app=%d focus=%d cursor=%d textlen=%u draw=%ums screen=%dx%d\n",
            g_rxCount, g_activeApp, g_focusIcon, g_cursor, g_text.length(), g_drawMs,
            M5.Display.width(), M5.Display.height());
    }

    // 键盘副屏状态（电量/时间/联网）：800ms 推一次，改动小到不影响手感
    if (millis() - g_lastStatMs > 800) { g_lastStatMs = millis(); bleStatusPush(); }
    delay(20);
}
