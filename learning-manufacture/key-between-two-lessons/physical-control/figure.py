"""Draw the training sequence and energy accounting from the two CSV tables."""
from pathlib import Path
from statistics import mean
import sys
from check import rows


def figure(root):
    cal = rows(root, "training.csv", "run")
    post = rows(root, "trials.csv", "run")
    ink, gray, rule = "#152e42", "#4b6478", "#dde5eb"
    blue, rust, teal, amber = "#0064ad", "#b54323", "#147d73", "#efb351"
    svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="1180" height="476" '
           'viewBox="0 0 1180 476" font-family="DejaVu Sans, sans-serif">',
           '<title>Learning and supply energy in the SKY130 receiver simulations</title>',
           '<desc>The left panel shows the stored voltage during ten pulses at each port. '
           'The right panel splits the bus energy into receiver, shunt and other demand.</desc>']

    def rect(x, y, w, h, color):
        svg.append(f'<rect x="{x:.2f}" y="{y}" width="{w:.2f}" height="{h}" fill="{color}"/>')

    def label(x, y, text, size=15, color=gray, weight=400, anchor="start"):
        svg.append(f'<text x="{x:.2f}" y="{y}" font-size="{size}" fill="{color}" '
                   f'font-weight="{weight}" text-anchor="{anchor}">{text}</text>')

    def line(x1, y1, x2, y2, color, width=1, dash="none"):
        svg.append(f'<path d="M{x1:.2f} {y1:.2f} L{x2:.2f} {y2:.2f}" stroke="{color}" '
                   f'stroke-width="{width}" stroke-dasharray="{dash}" fill="none"/>')

    rect(0, 0, 1180, 476, "#ffffff")
    label(32, 33, "SKY130   /   27 °C   /   MISMATCH SEED 2002", 14, teal, 700)
    line(32, 48, 1148, 48, rule)
    line(545, 68, 545, 439, rule)
    label(32, 88, "Bias during preparation", 23, ink, 700)
    label(32, 117, "Voltage after each single-port pulse, mV", 16)
    for k, color in enumerate((blue, rust)):
        x = 33+114*k
        line(x, 149, x+23, 149, color, 3)
        label(x+30, 154, f"Port {k+1}", 14)
    line(278, 149, 301, 149, gray, 2, "5 4")
    label(309, 154, "Write path blocked", 14)

    def xy(i, v):
        return 84+41*i, 371-(v-382)*22

    for level in range(382, 391, 2):
        x, y = xy(0, level)
        line(x, y, 494, y, rule)
        label(x-10, y+5, level, 14, anchor="end")
    for j in range(11):
        x, y = xy(j, 382)
        label(x, y+25, j, 14, anchor="middle")
    for run in ("off_a", "reg"):
        for port, color in ((1, blue), (2, rust)):
            seq = cal[run][10*port-10:10*port+1]
            pts = [xy(i, v[f"bias{port}_mV"]) for i, v in enumerate(seq)]
            for a, b in zip(pts, pts[1:]):
                if run == "off_a":
                    line(*a, *b, gray, 1.8, "5 4")
                else:
                    line(*a, *b, color, 2.8)
            if run == "reg":
                for i, (x, y) in enumerate(pts):
                    fill = color if i and seq[i]["fires"] else "#ffffff"
                    svg.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="4" fill="{fill}" '
                               f'stroke="{color}" stroke-width="2"/>')
    label(32, 434, "Filled points mark a FIRE on the active port.", 14)
    label(578, 88, "Energy per 440 µs period", 23, ink, 700)
    label(578, 117, "Mean of 64 test periods per circuit, nJ", 16)
    for x, name, color in ((579, "Receiver", teal), (729, "Shunt", amber), (860, "Other", rule)):
        rect(x, 138, 19, 14, color)
        label(x+27, 151, name, 14)
    label(1145, 151, "Receiver", 14, ink, 700, anchor="end")
    width = 346/730
    for i, (key, rev, name) in enumerate((("reg", "reg_b", "Kernel R"),
                                          ("feedback", "feedback_b", "Stepped"),
                                          ("clk_a", "clk_b", "Clocked"),
                                          ("rc_a", "rc_b", "RC delay"))):
        rr = post[key]+post[rev]
        assert len(rr) == 64
        a, b, total = [mean(v[k+"_nJ"] for v in rr) for k in ("load", "shunt", "bus")]
        y = 181+i*49
        label(578, y+19, name, 15, ink, 700)
        x = 690
        for energy, color in ((a, teal), (b, amber), (total-a-b, rule)):
            rect(x, y, energy*width, 25, color)
            x += energy*width
        label(1145, y+19, f"{a:.1f} nJ", 15, teal, 700, anchor="end")
    label(690, 396, 0, 14, anchor="middle")
    label(1034, 396, "≈ 726 nJ at bus", 14, anchor="end")
    label(578, 434, "The same ballast feeds every circuit.", 14)
    return "\n".join(svg+["</svg>"])+"\n"


if __name__ == "__main__":
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent
    (root/"comparison.svg").write_text(figure(root))
