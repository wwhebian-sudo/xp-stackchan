# 把壁纸图转成 320x240 RGB565 大端字节流（每像素 高字节在前）
from PIL import Image, ImageEnhance
import sys, os

src = sys.argv[1] if len(sys.argv) > 1 else "c1.jpg"
out = sys.argv[2] if len(sys.argv) > 2 else "../host/src/bliss.bin"

im = Image.open(src).convert("RGB")
w, h = im.size
# 先裁成 4:3（居中偏左，保留山丘主体），再缩到 320x240
tw, th = w, int(w * 3 / 4)
if th > h:
    th, tw = h, int(h * 4 / 3)
x0 = (w - tw) // 2
y0 = max(0, (h - th) // 2 - int(h * 0.02))
im = im.crop((x0, y0, x0 + tw, y0 + th)).resize((320, 240), Image.LANCZOS)
im = ImageEnhance.Sharpness(im).enhance(1.15)

buf = bytearray()
for y in range(240):
    for x in range(320):
        r, g, b = im.getpixel((x, y))
        v = ((r & 0xF8) << 8) | ((g & 0xFC) << 3) | (b >> 3)
        buf.append((v >> 8) & 0xFF)   # 高字节在前
        buf.append(v & 0xFF)

open(out, "wb").write(bytes(buf))
im.save(os.path.join(os.path.dirname(out), "..", "wall_preview.png"))
print("size", len(buf), "->", out)