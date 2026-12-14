# Quadratic tests of random local functions

**Nicolas Breuillaud** · [Read the paper · 41 pages](main.pdf) · [LaTeX source](main.tex) · [Partial Lean proofs](#lean-proofs) · [Reproduce the checks](#reproducibility)

Each of $m$ outputs applies a fixed predicate $P$ to an independent uniform ordered list of $d$ distinct seed positions. All outputs share one uniform seed of length $n$. After inspecting the public lists $H$, a test can choose any polynomial over $\mathbb F_2$ in the output bits. Let $D_b(H)$ be the largest absolute difference in acceptance probability between the generated output and a uniform word, over tests of degree at most $b$.

[Applebaum's Question 4.11](https://eccc.weizmann.ac.il/report/2015/027/revision/1/download/#page=21) asks which predicates and output lengths fool quadratic tests. The article gives exact answers for several families and for all Boolean predicates in two shorter ranges. Section 12 describes the limits of these arguments. The [follow-up results](#limits) resolve two of its examples.

## One predicate at three scales

For Tri-Sum-And, $P_5(x)=x_1+x_2+x_3+x_4x_5$, **the maximum quadratic gap tends to zero in probability exactly when $m=o(n^{3/2})$**. This includes $m=\lfloor n^{3/2}/\log n\rfloor$. The test can use any number of output pairs. A parity of the outputs of $P_5$ has degree at most two in the seed. Products of output bits can raise the seed degree to four.

| Length | Maximum quadratic gap | Proof |
| --- | --- | --- |
| $m=2n$ | Exponentially small in $n$ with high probability, with mean $3/(2n)+O(n^{-3/2})$ | Theorems D and E |
| Every sequence $m=m(n)$ | Convergence to zero in probability exactly when $m=o(n^{3/2})$ | Theorem B and Section 2.2 |
| $m\sim cn^{3/2}$ with $c^2>\alpha_6$, including $c=1$ | $D_2=3/4$ and $D_1=1/2$ with high probability | Proposition 8.4 |

When two parity triples coincide, the output XOR has gap at least $1/8$. Such pairs explain the leading term of the average at linear stretch. At $m\sim cn^{3/2}$ the probability of at least one triple collision tends to $1-e^{-3c^2}$.

### How the maximum gap arises

Let $\alpha_k$ be the random $k$-XORSAT threshold in equations per variable, equal to $d_k/k$ in [Coja-Oghlan et al., Theorem 1.1](https://arxiv.org/pdf/2301.09287#page=1). Consider a parity of $a\ge3$ bits plus an unshifted product of two other bits. At $m\sim c n^{3/2}$, about $c^2n$ products appear exactly twice. Adding the corresponding outputs cancels each repeated product. Conditional on the product list, the resulting linear forms can be coupled to independent uniform weight-$2a$ rows with a number of changes bounded in probability.

For $c^2>\alpha_{2a}$ the row deficit tends to infinity in probability. Two independent relations $u,v$ on the outputs suffice. The quadratic $(1+u)(1+v)$ accepts every generated word and one quarter of uniform words.

Counting unused seed positions alone gives $c^2>1-e^{-2ac^2}$. Section 8.3 shows that the XORSAT condition is strictly weaker for every fixed $a\ge3$. At $a=3$ and $c=0.99870$, only the XORSAT condition applies. The onset of the maximum gap remains open.

## Results and proofs

**Theorem A · Top monomials.** Write $D$ for the degree of $P$, $h$ for the fewest slots meeting every degree-$D$ monomial, and $\tau$ for the least weight of a nonzero Walsh coefficient of $(-1)^P$. For $D\ge2$ and fixed $\delta>0$, the three conditions

$$
m\le n^{D-\delta},\qquad m=o(n^{h/2}),\qquad m=o(n^{\tau/2})
$$

imply $D_2(H)\to0$ in probability. When $1\le\tau\le h$ and $\tau<2D$, the exact criterion is $m=o(n^{\tau/2})$. Section 2 constructs a predicate of locality $\lfloor5k/2\rfloor$ with threshold $m=o(n^{k/2})$ for each integer $k\ge3$. Sections 3–4 transfer a rank bound from separated monomials to the output coordinates.

**Theorem B · Independent parity labels.** A parity of $a\ge3$ bits plus any fixed non-affine Boolean function $g$ on disjoint bits fools every quadratic test at $m=o(n^{3/2})$. This condition is also necessary if $a=3$ and $\mathbb E(-1)^g\ne0$. Section 6 controls all nonlinear coordinates together. Sections 7–8 treat repeated products and their affine differences.

**Bias at a given rank.** For Tri-Sum-And at $m=o(n^{3/2})$, fix $b,\eta>0$. With high probability every quadratic $Q$ of polar rank $r\le\lceil\log n\rceil^b$ satisfies

$
\left|\mathbb E_X(-1)^{Q(F_H(X))}\right|\le 2^{-(1/2-\eta)r}.
$

Lemma 8.2 gives a support size of at least $s\dim D$ for every space $D$ of parity-label relations supported on polylogarithmically many rows, for any fixed integer $s\ge2$. Lemma 8.3 uses disjoint coordinate bases and Hölder's inequality to control the contribution of each fibre. Section 8.2 also gives a matching exponent of $1/2$ using disjoint rows.

**Theorem C · Near the degree bound.** For $D\ge2$ and $h,\tau\ge2D$, Section 5 gives convergence at $m\le n^D/\lceil\log n\rceil^{100d}$. The logarithmic exponent is not optimised.

**Theorem D · Boolean dichotomy.** At $m=\lfloor cn\rfloor$ for fixed $c>1$ and at $m=\lfloor n^{1+\varepsilon}\rfloor$ for fixed $0<\varepsilon<1/10$, convergence for parities and convergence for quadratics are each equivalent to non-affinity and 2-resilience. A 2-resilient predicate remains balanced when any two or fewer inputs are fixed. In the positive case the typical quadratic gap is at most $\exp(-\Omega(n))$ and $\exp(-\Omega(n^{1-10\varepsilon}))$, respectively.

**Theorem E · Mean gap.** Under the positive hypotheses of Theorem D, put $W_\tau=\sum_{|I|=\tau}|\widehat{(-1)^P}(I)|$ and $\mu=m^2/n^\tau$. For $b=1,2$,

$$
\mathbb E_H D_b(H)=\frac{\binom m2\tau!}{2n^\tau} W_\tau^2 + O(\mu^{3/2}+\mu/n).
$$

Section 11 retains a single exceptional pair in the comparison distribution. It gives $\mathbb E_H(D_2-D_1)=O(\mu^{3/2})$. On individual hosts the gaps can differ even when each pair of outputs is independent, as in Proposition 12.1.

**Theorem F · Finite alphabets.** Sections 9–10 give the quantitative bounds for sums of functions of one or two output letters with values in $\mathbb F_p$. The hypotheses are conditional uniformity under two pins and the absence of a nonconstant output function whose composition with $P$ splits into single-input terms. This recovers the group criterion for independently sampled rows. The [group-product paper](../quadratic-tests/README.md) treats regular hosts.

## Limits

Degree and resilience together do not determine the answer. At $m=\lfloor n^{3/2}\rfloor$, a parity of four bits plus one product has gap $3/4$ with high probability. The same parity plus four disjoint products has gap tending to zero. Both predicates have degree two and least Walsh weight four.

Theorems A and B of [Two sharp thresholds](../quadratic-fooling-thresholds/README.md#sharp-thresholds) settle two examples beyond these bounds. The quadratic gap vanishes for four parity bits plus four disjoint products at $m=\lfloor n^2/\log n\rfloor$ and for two parity bits plus majority on three disjoint bits at $m=\lfloor n^{7/5}\rfloor$. The [research guide](../../RESEARCH.md#open-problems) lists the remaining questions. These results concern linear and quadratic output tests.

## Related work

| Work | Relation to the result |
| --- | --- |
| [Mossel, Shpilka and Trevisan, Theorem 14](https://eccc.weizmann.ac.il/report/2003/043/download/#page=9) | Combine two seed blocks to obtain a five-local generator with small parity bias. |
| [Applebaum, Bogdanov and Rosen, Theorems 1.1–1.2](https://eccc.weizmann.ac.il/report/2011/126/download/) | Establish the predicate dichotomy for linear output tests, with the positive result extending to $\varepsilon<1/4$. |
| [O'Donnell and Witmer, Theorem III.1](https://www.cs.cmu.edu/~dwitmer/papers/csp-prg.pdf) | Bound parity bias for the five-bit predicate up to $n^{3/2-\delta}$. These parities can have degree two in the seed. Quadratics in the outputs can have degree four in the seed. |
| [Applebaum and Lovett, Definition 2, Lemma 3.1 and Corollary 4.2](https://eccc.weizmann.ac.il/report/2015/172/revision/1/download/#page=13) | The parameter $h$ is the first number of fixed inputs at which their minimum degree drops. Their partial-overlap argument gives the two-output lower bound. Theorem E bounds all quadratics in the presence of the pair and computes the leading constant. |
| [Couteau, Dupin, Méaux, Rossi and Rotella, Proposition 2](https://www.di.ens.fr/~mrossi/docs/prg_goldreich.pdf#page=15) | Identify linear equations from equal products and count the collisions. |
| [Pittel and Sorkin, Theorem 16](https://arxiv.org/pdf/1212.1905#page=30) and [Coja-Oghlan et al., Theorem 1.1](https://arxiv.org/pdf/2301.09287) | Provide the random XORSAT threshold. Proposition 8.4 transfers the rank deficit to the equations from repeated products. |
| [Applebaum, Barak and Wigderson, Theorems 9.1 and 11.2](https://www.boazbarak.org/Papers/ncpkcFull2.pdf) | The low-degree bound uses independent noise. The nonlinear expander result gives independence on small sets. All rows here use a common seed without fresh noise. |
| [Viola, Theorem 2](https://www.cs.columbia.edu/~viola/papers/d.pdf) | Adds independent small-bias sources. This decomposition is unavailable for a general fixed predicate. |
| [Haramaty and Shpilka, Theorem 1](https://eccc.weizmann.ac.il/report/2009/080/revision/1/download/#page=4) | Lemma 7.2 takes the common kernel of the linear forms in their decomposition of a biased cubic. |
| [Edmonds, Theorem 2](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn1-2p73_A1b.pdf#page=2) | The base packing criterion converts the support inequality for all subspaces into disjoint coordinate bases. |
| [Barak, Brakerski, Komargodski and Kothari, Section 6](https://eccc.weizmann.ac.il/report/2017/060/download/) and [Breuillaud](../quadratic-tests/README.md) | The group-product candidate and its regular-host analysis motivate the rank and lifting arguments. The independent-row proof uses second differences and a local tree argument. |
| [Bogdanov, Kothari and Rosen, Theorem 16](https://eccc.weizmann.ac.il/report/2023/098/download/) | Analyse a real statistic with a fourth-norm restriction in a planted experiment. The tests here are arbitrary quadratic phases on the outputs for a fixed public host. |
| [Tan and Vasudevan, revision 1](https://eccc.weizmann.ac.il/report/2025/139/) | Give a search-to-decision reduction for random local functions. The article here directly bounds a specified class of tests. |
| [Lee, Lovett, Nareddy and Viola](https://eccc.weizmann.ac.il/report/2026/251/) | Construct explicit generators for low-degree modular polynomials. Here the generator is prescribed by the predicate and the random lists. |

## Lean proofs

The [theorem map](../../learning-manufacture/lean/notes/BooleanQuadratic.md) lists the formalised parts of Theorems A–F. For Tri-Sum-And, [Lean](../../learning-manufacture/lean/RankThreshold.lean) proves the $m=o(n^{3/2})$ criterion for every linear test and for quadratic tests of arbitrary support with polar rank at most $R(n)$ when $R(n)^{960}\le n$ eventually. The sufficient direction for unrestricted quadratic tests still needs the high-rank estimate in `TriSum.high_suffices`.

[Build the proofs and run the audit](../../RESEARCH.md#verification).

## Reproducibility

Run the following commands in this directory with Python 3.10 or later. All five scripts use the standard library. The recorded outputs used Python 3.12.16.

```sh
python3 -B check.py | diff -u results.txt -
python3 -B stress.py | diff -u stress_results.txt -
python3 -B group_check.py | diff -u group_results.txt -
python3 -B tsa_check.py | diff -u tsa_results.txt -
python3 -B stretch_check.py | diff -u stretch_results.txt -
```

| Computation | Coverage |
| --- | --- |
| [Polynomial lengths](stretch_check.py) · [results](stretch_results.txt) | 112,336 Walsh coefficients, 3,072 phase identities, 54,740 three-row hosts, 33,280 kernel restrictions and a counterexample to dropping diagonal contributions. |
| [Local and matrix checks](check.py) · [results](results.txt) | 552 resilient truth tables, 18,252,800 choices of root and pair mask over recursive tree patterns, 6,946 scalar completions and 180 conditioned cuts. |
| [Exact enumeration and controls](stress.py) · [results](stress_results.txt) | All 32,768 quadratic tests up to constants on the five-row example, all 312,000 three-input alignments across the 520 nonlinear resilient five-bit predicates, 48 ternary-output cuts and 270 two-indicator completions. |
| [Tri-Sum-And identities](tsa_check.py) · [results](tsa_results.txt) | 196,608 combinations of row classes and polar matrices, 86,016 phase and basis pairs, all 65,536 four-by-four binary cuts, 4,032 cubic slices, 6,144 contractions, 443,748 nonempty blocks on parity kernels, 3,136 repeated third differences, 2,825 spaces checked for each $s=2,\ldots,6$, 16,408 cases for the weighted sum, 3,136 ordered label pairs, rational bounds for the XORSAT example and a maximum-gap example with six distinct triples. |
| [Group comparison](group_check.py) · [results](group_results.txt) | Anchored third-difference ranks for four groups in the earlier regular-host analysis. |

The scripts check finite instances and counterexamples. The [Lean proofs](#lean-proofs) cover separate mathematical statements.

To rebuild the PDF, run the following command in this directory with TeX Live, pdfLaTeX, Latin Modern, Charter and TikZ. The bibliography is inline. Three passes resolve the contents, citations and internal links.

```sh
for pass in 1 2 3
do
  pdflatex -interaction=nonstopmode -halt-on-error main.tex || exit 1
done
```

[Documentation licence](../../LICENSE-docs.md)
