# One-bit prediction in Tri-Sum-And

**Nicolas Breuillaud** · Research draft for independent review · 14 December 2026

[Manuscript · 14 pages](main.pdf) · [Literature review · 5 pages](survey.pdf) · [Finite checks](finite.py) · [Recorded results](results.txt)

## Can three uniform outputs predict a seed bit?

Each public row chooses five distinct positions in one uniform $n$-bit seed and returns $a+b+c+uv$ over $\mathbb F_2$. Rows are drawn independently. Consider three rows on eleven distinct seed positions.

$$
\begin{aligned}
Y_1 &= a+b+c+u_1v_1,\\
Y_2 &= a+b+d+u_2v_2,\\
Y_3 &= c+d+e+u_3v_3.
\end{aligned}
$$

The triple is jointly uniform. Its XOR predicts $e$ with probability **$9/16$** since the four other linear labels cancel and the three independent product signs each have mean $1/2$.

## When does this happen?

Fix a shortlist of $k$ seed positions **before** drawing the public lists. After inspecting the lists, choose one target from that shortlist and a prediction rule. Only then read the output values.

For $m=o(n^{3/2})$ outputs, the manuscript proposes a transition governed by

$$
\lambda = 54 k m^3/n^5.
$$

If $\lambda$ tends to zero, the best parity predictor has vanishing advantage. If $\lambda$ tends to infinity, the optimum is exactly $9/16$ with high probability. If $\lambda$ tends to a positive constant $\lambda_0$, the limiting probability of attaining $9/16$ is $1-e^{-\lambda_0}$. Taking $k=n$ gives the $n^{4/3}$ scale. A predetermined single target has vanishing advantage throughout $m=o(n^{3/2})$.

The [manuscript](main.pdf) also asks how many seed bits can be fixed while keeping every parity or quadratic acceptance gap from uniform small. The proposed conditions for convergence to zero in probability are on page 13.

| Maximum number of fixed bits | Condition on the output length |
| --- | --- |
| 0 | $m=o(n^{3/2})$ |
| 1 | $m=o(n^{4/3})$ |
| 2 | $m=o(n)$ |
| 3 or more | Eventually $m=0$ |

## Scope and dependencies

- The counts on pages 3–4 and the parity estimates on pages 5–6 and 10–12 are self-contained. They also give a bound for adaptive parity queries.
- For unrestricted quadratic tests, pages 7–9 adapt the rank argument from [Quadratic tests of random local functions](../boolean-quadratic-tests/main.tex). The main point to review is the initial fixing and its compatibility with Lemmas 6.1, 6.2, 7.3 and 7.4.
- The matching exponent for the unconditional bias on page 6 uses [Theorem D on the first biased support](../sharp-parity-bias/main.tex). The independent upper bound does not require that theorem.
- The [growing-degree result at $m=2n$](../local-generators-growing-degree/README.md) allows one fixed seed bit. The question for arbitrary growing-degree polynomials at superlinear lengths remains open.

The arguments are informal and have not been formalised in Lean. The finite checks cover examples and identities. The asymptotic claims need independent review, and priority has not been established. Page 14 credits the arguments adapted from Nicolas Breuillaud under [CC BY 4.0](../../LICENSE-docs.md).

## Reproduction

Run the checks in this directory with Python 3.10 or later and assertions enabled. They use only the standard library.

~~~sh
python3 finite.py > actual.txt
diff -u results.txt actual.txt
~~~

The script checks all 2,048 assignments of the three-row example, verifies the counts for three and five rows by two methods, tests the two-pin example, and enumerates all 128 quadratic tests on a fixed host and 1,099 alternating matrices of sizes one through five.

To rebuild the [paper](main.tex) and [review](survey.tex), install pdfLaTeX with Latin Modern, booktabs, hyperref and microtype, plus ReportLab and pypdf. The [build script](build.py) runs two TeX passes per document, adds running heads and bookmarks, and draws the Poisson curve.

~~~sh
python3 -m pip install reportlab pypdf
python3 build.py
~~~

The checked build used ReportLab 4.4.9 and pypdf 6.21.4. If pagination changes, review the manual page references and the list of running heads.

## AI assistance

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

The [repository statement](../../RESEARCH.md#credits) applies to the project as a whole.
