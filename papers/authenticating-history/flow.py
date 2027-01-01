"""Typeset the research note's observation model. Requires ReportLab."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

c = Canvas('flow.pdf', pagesize=(492, 115), invariant=1)
ink = '#142E46'
sea = '#006862'
ochre = '#87481B'


def label(x, y, s, sz=9, bold=False, colour=ink):
    c.setFillColor(HexColor(colour))
    c.setFont("Helvetica-Bold" if bold else "Helvetica", sz)
    c.drawCentredString(x, y, s)


def panel(x, y, w, h, title, first, second, bg, colour):
    c.setFillColor(HexColor(bg))
    c.roundRect(x, y, w, h, 5, fill=1, stroke=0)
    label(x + w/2, y+h/2+9, title, 10, True, colour)
    label(x + w/2, y+h/2-3, first)
    label(x + w/2, y+h/2-14, second)


def wire(x, y, mid, stop, ty, col=ink):
    c.setStrokeColor(HexColor(col))
    c.setLineWidth(1.0)
    c.lines([(x, y, mid, y), (mid, y, mid, ty), (mid, ty, stop, ty),
             (stop-4, ty-2.5, stop, ty), (stop-4, ty+2.5, stop, ty)])


panel(0, 29, 104, 57, "Private order", "Two lessons per pair", "Same multiset", "#ECF1F6", ink)
panel(135, 62, 165, 51, "Live recorder", "Reads the actual pairs and fixes", "one record for this event", "#E4F3F0", sea)
panel(135, 2, 165, 51, "Holder", "Retains order information and", "uses fresh coins for each proof", "#FBF0E4", ochre)
panel(337, 29, 155, 57, "Verifier", "Checks the registered record", "and asks a fresh question", "#ECF1F6", ink)
wire(104,57.5,118,131,87.5,sea)
wire(104,57.5,118,131,27.5,ochre)
wire(300,87.5,317,333,70,sea)
wire(300,27.5,317,333,45,ochre)
c.showPage()
c.save()
