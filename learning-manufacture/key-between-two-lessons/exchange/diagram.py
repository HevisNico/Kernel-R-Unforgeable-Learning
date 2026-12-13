"""Draw the common input and the two five-level alphabets with standard SVG."""
from pathlib import Path
from html import escape
import sys


def figure():
    ink, note, grey = "#132f48", "#3d586f", "#dce6ee"
    a, b, both = "#2359a1", "#af4b20", "#007267"
    svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="1180" height="510" '
           'viewBox="0 0 1180 510" font-family="DejaVu Sans, sans-serif">',
           '<title>What a shared voltage reveals</title>',
           '<desc>Two private drivers meet at one node. Of 25 ordered amplitude '
           'pairs per orientation, 16 are possible in both orientations.</desc>']

    def label(x, y, msg, size=15, color=note, weight=400, anchor="start"):
        svg.append(f'<text x="{x}" y="{y}" text-anchor="{anchor}" font-size="{size}" '
                   f'font-weight="{weight}" fill="{color}">{escape(msg)}</text>')

    def box(x, y, w, h, color, radius=4):
        svg.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{radius}" '
                   f'fill="{color}"/>')

    def line(path, color=ink, width=2):
        svg.append(f'<path d="{path}" stroke="{color}" stroke-width="{width}" fill="none" '
                   'stroke-linecap="round" stroke-linejoin="round"/>')

    box(0, 0, 1180, 510, "white", 0)
    label(32, 43, "One voltage reaches the detector", 23, ink, 700)
    label(32, 73, "The driver branches stay inside the private region.", 16)
    box(33, 99, 273, 242, "#f2f6fa", 10)
    label(49, 126, "PRIVATE INPUTS", 13, note, 700)
    for y, msg, color in [(178, "A", a), (286, "B", b)]:
        label(62, y+6, msg, 18, color, 700)
        line(f"M88 {y} h45 l6 -8 l10 16 l10 -16 l10 16 l10 -16 l10 16 l6 -8 H279 V232", color, 2.6)
        label(166, y-18, "10 kΩ", 15, color, 700, "middle")
    line("M279 232 H424")
    svg.append(f'<circle cx="279" cy="232" r="6" fill="{ink}"/>')
    line("M355 232 V273 M340 273 H370 M340 281 H370 M355 281 V304 M344 304 H366 "
         "M348 310 H362 M352 316 H358")
    label(356, 209, "Joint node", 15, ink, 700, "middle")
    label(377, 282, "10 pF", 13)
    box(425, 174, 193, 116, "#dff3ef", 9)
    label(521, 205, "Sample at 5 µs", 16, both, 700, "middle")
    label(521, 237, "0.30 to 0.90 V", 16, ink, 700, "middle")
    label(521, 265, "Latch the split bit", 15, note, 400, "middle")
    label(33, 376, "Voltage after the early pulse has settled", 16, ink, 700)
    left, span = 55, 520/1.35
    box(left+.30*span, 390, .60*span, 26, "#dff3ef", 0)
    line("M55 416 H575", note, 1.4)
    for val, text in [(0, "0"), (.3, "0.30"), (.9, "0.90"), (1.35, "1.35 V")]:
        x = left+val*span
        line(f"M{x} 416 v7", note, 1.4)
        label(x, 442, text, 14, note, 400, "middle")
    for x, u, v, title, color in [(66, 0, .009, "Both late", note),
                                 (285, .57, .63, "Split", both),
                                 (516, 1.15, 1.25, "Both early", note)]:
        box(left+u*span, 395, (v-u)*span, 16, color, 2)
        label(x, 474, title, 15, color, 700, "middle")
    line("M648 34 V477", grey)
    label(682, 43, "Which reader went first?", 23, ink, 700)
    label(682, 73, "Ordered pulse heights on split calls", 16)
    label(945, 110, "Late amplitude (V)", 15, ink, 700, "middle")
    svg.append(f'<text transform="translate(702 269) rotate(-90)" text-anchor="middle" '
               f'font-size="15" font-weight="700" fill="{ink}">Early amplitude (V)</text>')
    for i in range(6):
        label(790, 173+41*i, f"{1.15+.02*i:.2f}", 14, note, 400, "end")
        label(819+50*i, 137, f"{1.15+.02*i:.2f}", 14, note, 400, "middle")
        for j in range(6):
            ab, ba = i < 5 and j > 0, j < 5 and i > 0
            title, shade = (("?", both) if ab and ba else ("A", a) if ab else
                            ("B", b) if ba else ("", grey))
            box(796+50*j, 148+41*i, 46, 37, shade)
            label(819+50*j, 173+41*i, title, 17, "white", 700, "middle")
    label(682, 423, "16 of 25 pairs per order fit either reader.", 16, both, 700)
    label(682, 451, "A or B marks the early reader when known.", 15)
    label(682, 476, "The two grey corners cannot occur.", 15)
    return "\n".join(svg+["</svg>", ""])


if __name__ == "__main__":
    (Path(sys.argv[1])/"common.svg").write_text(figure())
