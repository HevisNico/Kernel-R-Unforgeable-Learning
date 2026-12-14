# Authenticating a history while hiding its key

**Nicolas Breuillaud** · Research note for review · 14 December 2026

[Manuscript](main.pdf) · [LaTeX source](main.tex) · [Finite checks](finite.py) · [Recorded output](results.txt)

This standalone note studies an extension of the [Sealed Lived Key](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/79c17ec087c76d2252d75abd2ff01b0e6fa1d27f/learning-manufacture/lean-bridges/the_key.md) in Kernel R. It builds on the slot structure of [PR 83](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/83) and the first-occurrence semantics of [OrderGoldreich.lean](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/79c17ec087c76d2252d75abd2ff01b0e6fa1d27f/learning-manufacture/lean/OrderGoldreich.lean). The Lean links in the note refer to commit 79c17ec087c76d2252d75abd2ff01b0e6fa1d27f.

## Main distinction

A private orientation determines which member of each lesson pair comes first. The order of the pair blocks can independently encode a uniform mask. In the private schedule variant, permuting 58 existing blocks suffices for any prime order of 257 bits. That option preserves the 128 groups and the uniform distribution of the orientation word for a 256-bit key. These counts describe entropy and encoding capacity. They do not measure resistance to any concrete algorithm.

The designated key has perfect secrecy against the views in Sections 3 and 4. A holder keeps the full correlated witness. A public verifier could never distinguish the holder from someone sampling an independent key if the prover had only the perfectly hidden key and public information.

An authentic, private recorder has to bind a single event while it occurs. Verification is interactive. The note treats false statements, finding a compatible history and later impersonation as separate games. The reductions assume classical discrete logarithm hardness and honest setup. They exclude live relays, exposure of private order, secret-dependent side information and record substitution. They give no proof of a physical device or a person's identity. The new reductions have not been formalised in Lean.

## Contents

- [main.pdf](main.pdf) contains the eight-page paper, including proofs, limitations and source links. Its LaTeX source is [main.tex](main.tex).
- [flow.pdf](flow.pdf) is the diagram included on the first page. Its editable source is [flow.py](flow.py).
- [finite.py](finite.py) enumerates distributions in the additive group of order five, where there is no cryptographic hardness.
- [results.txt](results.txt) contains the expected output.

## Finite checks

Use Python 3.10 or later with the standard library. Run from `papers/authenticating-history/` with assertions enabled.

~~~sh
python3 -I -B finite.py | diff -u results.txt -
~~~

The fixed schedule check examines all 1,048,576 orientation words. It accepts 655,360 legal words and checks identical key counts separately for each of 208,640 public records. The private schedule check constructs and decodes each of 5,120 histories, compares all four possible key values on each of 560 records and verifies equality even when the normalised word is known. It also checks the factorial inequalities and selected boundary ranks for the 58-block encoding.

A separate audit example compares the full distributions for all 3,125 deterministic rules mapping the first message to a challenge. A negative control exhibits total variation distance 1/4 when a three-bit draw is reduced modulo five. These are arithmetic checks on small examples. The general claims depend on the proofs and assumptions in the text.

## Typesetting

Use pdfLaTeX with the packages listed in `main.tex`. The included diagram is ready to use. To redraw it first, run `python3 flow.py` with ReportLab installed. Both passes below are needed for internal links.

~~~sh
export SOURCE_DATE_EPOCH=1797206400 FORCE_SOURCE_DATE=1
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
~~~

The five-slot example adapts [the PR 83 manuscript](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/da1851e85214354e7c8f21ecc4e1fa5a7e0be351/papers/local-generators-growing-degree/main.pdf) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The note groups the linear slot classes and adds two explicit order encodings, a commitment and a selective verification protocol.

## AI assistance

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

The [repository statement](../../README.md#origin-ai-assistance-and-license) applies to the project as a whole. The code is covered by the [MIT license](../../LICENSE) and the manuscript and other non-code material by [CC BY 4.0](../../LICENSE-docs.md).
