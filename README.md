# StackChan × Cardputer ADV — XP 桌面仿真

把 **M5Stack StackChan（CoreS3）** 的 320×240 屏幕变成一台 Windows XP 风格的桌面电脑，
**Cardputer ADV** 当无线键盘（BLE 链路）——两块 M5 设备凑一套能打字、能点图标、能开关机的小电脑。

两个 PlatformIO 工程：

| 目录 | 设备 | 角色 |
|---|---|---|
| `host/` | StackChan（CoreS3，16 MB Flash） | 主机：渲染 XP 桌面、窗口、应用、音频、网页服务 |
| `kbd/` | Cardputer ADV（StampS3，8 MB Flash） | 键盘端：把 Cardputer 键盘的按键通过 BLE 发给 host |

## 能干什么

- **XP 桌面**：Bliss 风格壁纸、桌面图标、任务栏、开始菜单、鼠标指针（方向键移动）
- **窗口管理**：拖动、关闭、最小化、多任务
- **小应用**：计算器、记事本（多行 + 滚动）、回收站（真实删除/还原）、文件管理器、About 系统信息
- **模拟 QQ**：内联聊天窗 + 网页版 QQ 界面（`http://<设备IP>/qq`）
- **板载网页服务**：改配置 / 收件箱 / 看摄像头（`/cam.rgb`）
- **音乐播放器**：千千静听风格，读 SD 卡里的歌，开机音 / 关机音（WAV）
- **开关机流程**：XP 开机画面 + 开关机音乐 + 关机画面；屏幕保护（60 秒无按键 → 星空）
- **联网**：开机自动连 WiFi + NTP 对时 + 掉线重连；设备上可直接填 WiFi（配置页）

## 硬件与依赖

- StackChan CoreS3（带屏幕、摄像头、扬声器、麦克风、SD 卡槽）
- Cardputer ADV
- PlatformIO 依赖（两个工程各自的 `platformio.ini` 里已写）：
  - host：`M5Unified`、`M5GFX`、`ESP8266Audio`、`esp32-camera`
  - kbd：`M5Cardputer`、`M5Unified`、`M5GFX`

## 编译 / 烧录

```powershell
$pio = "$env:USERPROFILE\.platformio\penv\Scripts\platformio.exe"

Set-Location host; & $pio run                       # 编译 host
Set-Location kbd;  & $pio run                       # 编译 kbd

Set-Location host; & $pio run -t upload --upload-port COM5   # 烧 StackChan
Set-Location kbd;  & $pio run -t upload --upload-port COM6   # 烧 Cardputer ADV
```

> ⚠️ host 编译前需要先准备壁纸文件 `host/src/bliss.bin`（见下）。

### 壁纸 `host/src/bliss.bin`

`host/platformio.ini` 里通过 `board_build.embed_files = src/bliss.bin` 把一张
320×240 RGB565（高字节在前，153,600 字节）的原始帧编进固件。

**仓库不附带原版 Bliss 照片（版权原因）。** 自己找一张 4:3 的图片生成即可：

```bash
python wall/mk_wall.py 你的图片.jpg host/src/bliss.bin
```

脚本会居中裁成 4:3 → 缩到 320×240 → 顺手锐化 → 写出 RGB565 大端字节流。

### 默认 WiFi

`host/src/main.cpp` 里 `WIFI_SSID_DEFAULT` / `WIFI_PASS_DEFAULT` 默认是**空字符串**，
设备开机后按屏幕提示在配置页填 WiFi 即可（也可在编译前直接改这两个常量）。

## 键盘映射（Cardputer → host）

Cardputer 的按键经 BLE 发到 host，修饰键（Shift/Ctrl/Alt/Fn）随帧上传，host 端处理光标移动、窗口关闭、开始菜单等。
协议帧格式与键位标定过程较长，细节见 `host/src/main.cpp` 顶部的宏与注释。

## 已知限制

- 屏幕回读（截图）做不了；调试靠串口日志。
- 物理键盘没有独立 Esc，开始菜单键位做过重绑。
- kbd 端 USB CDC 日志不输出（不影响链路）。
- 仅支持 16 MB Flash 的 CoreS3；8 MB 的 Core2 / Basic 烧了起不来。

## 许可

MIT