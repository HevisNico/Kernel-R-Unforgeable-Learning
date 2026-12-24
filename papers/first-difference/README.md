# At what order can two phase states differ?

**Kernel R · 23 December 2026 · Research note for independent review**

[Paper, 14 pages](paper.pdf) · [LaTeX](paper.tex) · [Prior work](priority.md) · [Search notes](search-log.md) · [Finite checks](check.py) · [Results](checks.txt)

A Boolean function gives a sign for every input. Can several ways of comparing those signs distinguish small circuits from large ones?

For any power of two $L=2^r$ with $r\ge 3$, the note proposes one construction with two exact thresholds. Below $L$, all joint laws of translated samples and all polynomial invariants under separate changes of basis on the qubits agree with a common reference. Even the singular values on **every bipartition** agree. At $L$, one correlation and one explicit local unitary invariant both recover the fraction of inputs accepted by an arbitrary Boolean function $f$.

## An example at order eight

Index four amplitudes and four conjugate amplitudes by the vertices of a cube. Give each qubit one of the three edge directions. Pair its indices at the ends of the corresponding edges. The resulting invariant $I$ uses four copies of the density matrix and has total degree eight in amplitudes and conjugates.

For $f$ on one bit the formula on [page 10](paper.pdf#page=10) gives the following ratios.

| Values of $f$ | Fraction accepted | $I(\psi_f)/I(\psi_0)$ |
| --- | ---: | ---: |
| 00 | 0 | 1 |
| 01 or 10 | 1/2 | 7/8 |
| 11 | 1 | 3/4 |

Degree counts amplitude and conjugate factors **together**. The first difference is against the zero reference. Equal acceptance fractions can give the same displayed invariant.

## Why this matters for circuits

[Corollary 4](paper.pdf#page=13) allows any prescribed $D(N)=o(N/\log N)$. Along increasing input lengths $N$, a function with a polynomial-size formula and one with superpolynomial circuit size agree on both collections of tests through order $D(N)$. Their spectra on every cut agree. Every exact circuit sequence on either side has input expansion $\theta_X=1$. Both admit formulas without shared internal gates when size is unrestricted.

The hard examples come from counting. No explicit language in NP receives a superpolynomial circuit lower bound. If $f$ tests assignments of a supplied CNF formula, the exact contraction encodes its number of satisfying assignments. The resulting states have polynomial descriptions. The relative change for one satisfying assignment can be exponentially small. No efficient estimation claim is made.

## Guide to the proof

- [Pages 2–4](paper.pdf#page=2) give the theorem and a sequence of power vectors. A short binary relation must fill an entire selector cube.
- [Pages 5–6](paper.pdf#page=5) show why two pairs must change a common **bit**. Distinct field symbols alone do not ensure this. A spanning family of product tests resolves the issue.
- [Pages 7–8](paper.pdf#page=7) derive the translated laws, a sample-size lower bound, all bipartition spectra and the circuit cut result.
- [Pages 9–10](paper.pdf#page=9) prove cancellation at lower degree and count the surviving terms at degree $L$.
- [Pages 11–14](paper.pdf#page=11) bound the Boolean formula overhead, choose the asymptotic scales and discuss sources and checks.

The graph parameter here marks the input vertices of a circuit, as in [Counting inputs across a circuit cut](../randomized-boolean-branching-programs/shifted-tables/input-cuts.pdf). The comparisons apply to the stated tests. They do not address every possible statistic or a minimum subject to an arbitrary circuit budget.

## Reproduction

From this directory, with Python 3.10+ and a TeX Live installation containing the packages in [layout.tex](layout.tex), run

```sh
python3 check.py | diff -u checks.txt -
sh build.sh
```

The Python checks need no third-party packages. They test separate lemmas and small examples. The 13-bit example checks all oriented cuts on a shortened illustration. It is separate from the field construction. No finite check certifies the asymptotic arguments.

## Research roles

Nicolas Breuillaud coordinates Kernel R and posed the question about combining invariants from different fields. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, drafted the note and ran the checks. The arguments await independent review. There is no Lean verification or claim of priority.
