# Authenticating a history while hiding its key

**Nicolas Breuillaud** · Research note for review · 14 December 2026

[Manuscript](main.pdf) · [LaTeX source](main.tex) · [Group checks](finite.py) · [Binary checks](binary.py)

This standalone note studies an extension of the [Sealed Lived Key](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/79c17ec087c76d2252d75abd2ff01b0e6fa1d27f/learning-manufacture/lean-bridges/the_key.md) in Kernel R. It builds on the slot structure of [PR 83](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/83) and the first-occurrence semantics of [OrderGoldreich.lean](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/79c17ec087c76d2252d75abd2ff01b0e6fa1d27f/learning-manufacture/lean/OrderGoldreich.lean). The Lean links in the note refer to commit 79c17ec087c76d2252d75abd2ff01b0e6fa1d27f.

## Reading guide

Both records require a private recorder that measures the accepted sequence and fixes exactly one record for an independently identified event. Both hide the designated key perfectly under the specified sampling and disclosure rules. The holder keeps correlated private information beyond the key.

| Part | What it establishes | What it assumes |
| --- | --- | --- |
| Sections 2–8 | Binding, interactive verification of facts and resistance to later impersonation | Honest setup and classical discrete logarithm hardness |
| Sections 9–13 | Binary openings, live audits and bounded public approvals | Fresh graph and polynomial-size parity circuits of fixed **total** depth for the adversarial computation |
| Appendices A–B | Conditional extension with one-time certificates | Any-preimage hardness of an auxiliary function and an issuer protecting every undisclosed seed |

The private schedule in the group construction can encode a 257-bit prime-order mask by permuting 58 existing blocks. The binary construction has a separate schedule. At scale $s$ it uses $500s^2$ lesson pairs, $2s$ key bits and $s$ slots. These counts give no numerical security recommendation.

## What the binary result says

Right multiplication reduces parity of paths on any ordered directed acyclic graph to a uniform graph. Theorem 9 bounds **joint recovery of all coordinates** by low-degree polynomials. Theorem 10 uses the resulting circuit bound to analyse a different opening by the actual holder and a fresh approval by an outsider. Section 13 also treats interactive audits.

The depth budget includes preprocessing after observing the event and the composition of earlier interactions. Advice is independent of the fresh instance. A sequential machine can solve the binary equations in polynomial time. Proposition 11 explains why a public filter on the original two candidates cannot fix this limitation.

The appendix uses an additional table of preimage receipts in the spirit of Lamport signatures. One slot authorises at most one distinct word. Reusing it for two words leaks key coordinates. The proposed local function has no proven general one-wayness here. Section B.2 asks how to obtain equal output laws from two representations while keeping witness conversion hard.

None of these results authenticates the physical capture path. The note excludes live relays, exposure of private order, secret-dependent side information and record substitution. The new proofs have not been formalised in Lean.

## Switching the pin

Two [research notes and their checks](switching/README.md) examine the question in Appendix B.2 without changing either enrolment in the manuscript. The [first note](switching/quadratic-switch.md) relates switching on square hosts to inverting arbitrary binary quadratic permutations. The [second](switching/cycle-inversion.md) gives a polynomial-time inverse when the quadratic part is a full cycle in some input and output bases. The general inversion problem remains open.

## Reproduce the checks

Use Python 3.10 or later with the standard library and assertions enabled. Run from `papers/authenticating-history/`.

~~~sh
python3 -I -B finite.py > actual-group.txt
diff -u results.txt actual-group.txt
python3 -I -B binary.py > actual-binary.txt
diff -u binary-results.txt actual-binary.txt
~~~

- [finite.py](finite.py) reproduces [results.txt](results.txt). It checks 208,640 fixed-schedule records, 560 private-schedule records and 3,125 challenge rules. A negative control detects the bias from reducing three uniform bits modulo five.
- [binary.py](binary.py) reproduces [binary-results.txt](binary-results.txt). It exhausts the 4,096 pairs of four-vertex matrices, checks all 1,024 ordered graphs on five vertices and computes a finite dimension bound by counting subsets. Three synthetic sequences exercise the actual block encoding. The appendix checks include 131,072 projected histories, a reuse control and an exact distribution test with a many-to-one map.

These tests illustrate the algebra and distributions. They do not prove asymptotic hardness. [main.tex](main.tex) includes the new [binary.tex](binary.tex), which contains Sections 9–13 and both appendices. The editable source for [flow.pdf](flow.pdf) is [flow.py](flow.py).

## Typesetting

Keep `binary.tex` beside `main.tex` and use pdfLaTeX with the packages listed in `main.tex`. The included diagram is ready to use. To redraw it first, run `python3 flow.py` with ReportLab installed. Both passes below are needed for internal links.

~~~sh
export SOURCE_DATE_EPOCH=1797206400 FORCE_SOURCE_DATE=1
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
~~~

The five-slot example adapts [the PR 83 manuscript](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/da1851e85214354e7c8f21ecc4e1fa5a7e0be351/papers/local-generators-growing-degree/main.pdf) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The note groups the linear slot classes and adds two explicit order encodings, a commitment and a selective verification protocol. The new path argument uses five-coordinate permutations and a separate random graph.

## AI assistance

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

The [repository statement](../../README.md#origin-ai-assistance-and-license) applies to the project as a whole. The code is covered by the [MIT license](../../LICENSE) and the manuscript and other non-code material by [CC BY 4.0](../../LICENSE-docs.md).
