"""Build the manuscript and literature review with pdfLaTeX, ReportLab and pypdf."""

from io import BytesIO
from math import exp
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from pypdf import PdfReader, PdfWriter
from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
from reportlab.pdfgen import canvas

ROOT = Path(__file__).resolve().parent
LEFT = 20 * 72 / 25.4
RIGHT = A4[0] - LEFT
HEIGHT = A4[1]
INK, TEAL, GREY, RED = '#112E40', '#006C65', '#496072', '#A44421'
HEADINGS = {
    'main': (
        'One-bit prediction in Tri-Sum-And',
        'RANDOM LOCAL FUNCTIONS',
        ['Model and main claim', 'Statements', 'Small supports', 'Configuration counts',
         'Exponential bound', 'Adaptive parity queries', 'Rank transfer',
         'Product and affine blocks', 'Rank reduction', 'Short frequencies',
         'Entropy and optimality', 'Consequences and checks', 'Two or more pins',
         'Related work and references'],
    ),
    'survey': (
        'What three outputs reveal about one seed bit',
        'LITERATURE REVIEW',
        ['Choosing a target', 'The closest results', 'Related models',
         'Results from Kernel R', 'The cost of a second pin'],
    ),
}


def typeset(stem, directory):
    # Keep intermediate files separate from the published PDFs.
    env = dict(os.environ, SOURCE_DATE_EPOCH='1797206400', FORCE_SOURCE_DATE='1')
    for _ in range(2):
        run = subprocess.run(
            ['pdflatex', '-interaction=nonstopmode', '-halt-on-error', '-no-shell-escape',
             f'-output-directory={directory}', f'{stem}.tex'],
            cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            text=True, errors='replace',
        )
        if run.returncode:
            raise RuntimeError(run.stdout[-2400:])
    for line in run.stdout.splitlines():
        if 'Warning:' in line or 'Overfull' in line:
            print(stem, line)
    return PdfReader(directory / f'{stem}.pdf')


def stationery(section, headings, plot):
    buf = BytesIO()
    page = canvas.Canvas(buf, pagesize=A4, pageCompression=1, invariant=1)

    def label(x, y, string, size=9, fill=GREY, bold=False, align='left'):
        page.setFillColor(HexColor(fill))
        page.setFont('Helvetica-Bold' if bold else 'Helvetica', size)
        draw = {'left': page.drawString, 'center': page.drawCentredString,
                'right': page.drawRightString}[align]
        draw(x, HEIGHT - y, string)

    def line(x1, y1, x2, y2, stroke='#B9CED1'):
        page.setStrokeColor(HexColor(stroke))
        page.setLineWidth(0.65)
        page.line(x1, HEIGHT - y1, x2, HEIGHT - y2)

    def poisson_curve():
        label(LEFT, 677, 'LIMITING PROBABILITY OF A TARGET WITH SUCCESS 9/16', 9.1, INK, True)
        left, right, base, span = LEFT + 30, LEFT + 258, 753, 58
        for y in (0, 0.5, 1):
            line(left, base - y * span, right, base - y * span)
            label(left - 7, base - y * span + 3, f'{100*y:g}%', 8, align='right')
        for x in range(5):
            label(left + (right-left)*x/4, base + 13, str(x), 8, align='center')
        path = page.beginPath()
        path.moveTo(left, HEIGHT - base)
        for j in range(1, 201):
            mean = j / 50
            path.lineTo(left + (right-left)*mean/4, HEIGHT - base + span*(1-exp(-mean)))
        page.setStrokeColor(HexColor(TEAL))
        page.setLineWidth(1.9)
        page.drawPath(path)
        a, b = left + (right-left)/4, base - span*(1-exp(-1))
        page.setDash(2.5, 2.5)
        line(a, base, a, b, RED)
        page.setDash()
        page.setFillColor(HexColor(RED))
        page.circle(a, HEIGHT - b, 3.2, stroke=0, fill=1)
        label((left+right)/2, base + 26, 'Limiting mean number of eligible triples',
              8.3, align='center')
        label(LEFT + 282, 701, '63.2%', 17, RED, True)
        label(LEFT + 282, 718, 'When the mean tends to one, this is the', 9, INK)
        label(LEFT + 282, 730, 'chance of finding at least one triple.', 9, INK)
        label(LEFT + 282, 751, 'The curve follows the Poisson law on', 9)
        label(LEFT + 282, 763, 'page 4 of the manuscript.', 9)

    for i, subject in enumerate(headings):
        page.setFillColor(HexColor(TEAL))
        page.rect(LEFT, HEIGHT - 39.5, 4, 11.2, stroke=0, fill=1)
        label(LEFT + 11, 38, 'KERNEL R', 10.1, INK, True)
        label(LEFT + 78, 38, '/   ' + section, 8.6, TEAL, True)
        label(RIGHT, 38, '14 DECEMBER 2026', 8.6, align='right')
        line(LEFT, 49, RIGHT, 49)
        line(LEFT, 791, RIGHT, 791)
        label(LEFT, 808, 'RESEARCH DRAFT', 8.6, TEAL, True)
        label((LEFT+RIGHT)/2, 808, subject, 9.1, align='center')
        label(RIGHT, 808, f'{i+1:02}   /   {len(headings):02}', 9, GREY, True, 'right')
        if plot and i == 0:
            poisson_curve()
        page.showPage()
    page.save()
    buf.seek(0)
    return PdfReader(buf)


def build(stem, directory):
    title, section, headings = HEADINGS[stem]
    src = typeset(stem, directory)
    if not src.metadata or not src.metadata.author:
        raise ValueError(f'Missing author in {stem}.tex')
    if len(headings) != len(src.pages):
        raise ValueError(f'Update the page references and running heads for {stem}.')
    background = stationery(section, headings, plot=(stem == 'survey'))
    writer = PdfWriter()
    for i, original in enumerate(src.pages):
        page = writer.add_page(original)
        page.merge_page(background.pages[i], over=False)
        writer.add_outline_item(headings[i], i)
    writer.add_metadata({'/Title': title, '/Subject': 'Kernel R | Tri-Sum-And',
                         '/Author': src.metadata.author,
                         '/Creator': 'pdfLaTeX, ReportLab and pypdf'})
    out = directory / f'{stem}-final.pdf'
    with out.open('wb') as stream:
        writer.write(stream)
    print(f'{stem}.pdf: {len(src.pages)} pages', flush=True)
    return out


if __name__ == '__main__':
    with TemporaryDirectory(dir=ROOT) as temp:
        ready = {name: build(name, Path(temp)) for name in HEADINGS}
        for name, result in ready.items():
            result.replace(ROOT / f'{name}.pdf')
