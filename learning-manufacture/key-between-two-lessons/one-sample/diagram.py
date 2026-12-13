"""Plot model bounds and simulated logic windows on independent time axes."""
from pathlib import Path
from math import log
import sys
from replay import read


def figure(folder):
    dark, text, grey = "#162e44", "#3f5b72", "#d8e3ea"
    blue, teal, rust = "#2667b1", "#027668", "#af4b20"
    colors = (blue, teal, rust)
    titles = ("Both early", "Split", "Both late")
    svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="1160" height="467" '
           'viewBox="0 0 1160 467" font-family="DejaVu Sans, sans-serif">',
           '<title>One binary decision from a shared firing</title>',
           '<desc>The middle pulse alone passes a current threshold in the hybrid '
           'model. In SPICE only the split logic window overlaps the strobe.</desc>']

    def label(x, y, msg, size=15, color=text, weight=400, anchor="start"):
        svg.append(f'<text x="{x:.2f}" y="{y:.2f}" font-size="{size}" fill="{color}" '
                   f'font-weight="{weight}" text-anchor="{anchor}">{msg}</text>')

    def box(x, y, w, h, color, opacity=1):
        svg.append(f'<rect x="{x:.2f}" y="{y:.2f}" width="{w:.2f}" height="{h:.2f}" '
                   f'fill="{color}" opacity="{opacity}"/>')

    def stroke(points, color, width=1, dash="none"):
        path = " ".join(f"{x:.2f},{y:.2f}" for x, y in points)
        svg.append(f'<polyline points="{path}" fill="none" stroke="{color}" '
                   f'stroke-width="{width}" stroke-dasharray="{dash}"/>')

    box(0, 0, 1160, 467, "#ffffff")
    label(32, 34, "KERNEL R   /   ONE PUBLIC BIT", 15, teal, 700)
    label(1128, 34, "00 → 0      01 → 1      10 → 1      11 → 0", 16, dark, 700, "end")
    box(32, 49, 1096, 1, grey)
    box(580, 72, 1, 347, grey)
    label(32, 92, "Hybrid model", 24, dark, 700)
    label(32, 119, "Canonical pulses at the midpoints of the FIRE ranges", 15)
    label(612, 92, "Transistor simulations", 24, dark, 700)
    label(612, 119, "119 intervals between the two detector transitions", 15)

    def x(t):
        return 76+(t-1.6)*460/.8

    def y(current):
        return 354-121*current

    for level in (0, .5, 1, 1.5):
        h = y(level)
        stroke([(76, h), (536, h)], grey)
        label(62, h+5, f"{level:g}", 14, anchor="end")
    for j in range(5):
        t = 1.6+.2*j
        label(x(t), 378, f"{t:.1f}", 14, anchor="middle")
    box(x(2.05), 156, x(2.09)-x(2.05), 198, "#f5c247", .4)
    stroke([(76, y(1.06)), (536, y(1.06))], dark, 1.6, "5 4")
    label(80, y(1.06)-8, "1.06", 13, dark)
    for i, t in enumerate((1.747, 1.998, 2.147)):
        curve = [(x(t), y(0))]
        for j in range(81):
            u = t+(2.4-t)*j/80
            curve.append((x(u), y(log(4)*4**(t-u))))
        stroke(curve, colors[i], 2.7)
        label(x(t)+4, 163, titles[i], 14, colors[i], 700)
    label(306, 405, "Slot time, model units", 15, dark, 600, "middle")
    label(32, 441, "The clock samples current between 2.05 and 2.09.", 15)

    def u(t):
        return 718+(t-4)*408/15

    runs = read(folder, "readings.csv")
    for t in (4, 7, 10, 13, 16, 19):
        stroke([(u(t), 159), (u(t), 355)], grey)
        label(u(t), 378, t, 14, anchor="middle")
    box(u(11.7), 159, u(11.9)-u(11.7), 196, "#f0ac06")
    label(u(11.8), 153, "Strobe", 13, dark, 700, "middle")
    for i in range(3):
        bars = sorted((r["on_us"], r["off_us"]) for runs0 in runs.values()
                      for r in runs0 if (0, 1, 1, 2)[int(r["label"])] == i)
        top = 170+65*i
        label(612, top+26, titles[i], 15, colors[i], 700)
        for j, (a, b) in enumerate(bars):
            box(u(a), top+44*j/len(bars), u(b)-u(a), 44/len(bars)+.12, colors[i], .85)
    label(922, 405, "Time from planned early onset, µs", 15, dark, 600, "middle")
    label(612, 441, "Only the split intervals cover the strobe.", 15)
    return "\n".join(svg+["</svg>"])+"\n"


if __name__ == "__main__":
    folder = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent
    (folder/"gate.svg").write_text(figure(folder))
