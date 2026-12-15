# Quadratic tests of random local functions at the degree bound

**Nicolas Breuillaud** · 13 December 2026

[Paper (PDF, 20 pages)](main.pdf) · [LaTeX source](main.tex) · [Finite checks](density_check.py) · [Expected output](density_results.txt)

Each of $m$ outputs applies a fixed Boolean predicate to an independent ordered list of distinct positions in one uniform $n$-bit seed. The lists are public. After seeing all of them, a test may use any polynomial of degree at most two over $\mathbb F_2$ in the outputs. The paper studies convergence in probability of the largest acceptance gap from uniform.

## Results

Let $D\ge 2$ be the degree of the predicate, $b$ the number of degree-$D$ monomials, $h$ the minimum number of slots meeting them all, and $\tau$ the least weight of a nonzero Walsh coefficient of its sign.

- **Theorem A** applies when $h\ge 2D$. The top monomials may overlap.
- **Theorem B** applies when $b\ge D+1$ and all the top monomials are pairwise disjoint.

Under either hypothesis, if $\tau\le 2D$ the gap tends to zero exactly when $m=o(n^{\tau/2})$. If $\tau>2D$, the paper gives sufficient positive constants on the $n^D$ scale. The lower-degree terms are unrestricted.

### Three and four products

**Theorem C** treats degree-two predicates with three or four disjoint quadratic monomials. Both constants in each row multiply $n^2$.

| Disjoint products | Convergence $c_-$ | Obstruction $c_+$ |
| --- | --- | --- |
| 3 | $0.2175834$ | $0.282630$ |
| 4 | $0.1901824$ | $0.287640$ |

- If $\tau>4$ and $\limsup m/n^2\le c_-$, the maximum gap tends to zero in probability.
- If $\liminf m/n^2\ge c_+$, the maximum gap is at least $1/2-2^{-\kappa n^2}$ with high probability for some constant $\kappa>0$. This direction allows arbitrary lower-degree terms and imposes no condition on $\tau$.

For the XOR of $a$ parity bits and $b$ disjoint products on distinct slots, $\tau=a$. When $a=4$ the exact criterion is $m=o(n^2)$ by Theorem B. For fixed $a\ge5$ both parts of Theorem C apply. In particular, four products give convergence at $m=\lfloor n^2/10\rfloor$.

The [joint response analysis](../quadratic-bias-and-joint-responses/README.md#density-bounds) improves the sufficient coefficients to $0.230371$ and $0.202850$, respectively. The obstruction coefficients above still apply.

### How the constants arise

Section 9.1 certifies convergence by rounding each iterate upwards. The exact boundary of the sufficient recursion lies between $0.2175834319639756$ and $0.2175834319639757$ for three products, and between $0.1901824712685231$ and $0.1901824712685232$ for four. Failure of the recursion alone gives no distinguishing test.

Sections 9.2–9.6 count the equations on quartic coefficients. Removing duplicates gives obstructions at $0.282766n^2$ and $0.287643n^2$. Some further equations are sums of retained equations. Eliminating these in order gives the smaller coefficients $c_+$ in the table. The remaining space of quadratic relations contains a form of rank proportional to $n^2$ at that length.

The sharp constants and the classification for arbitrary predicates in [Applebaum's Question 4.11](https://eccc.weizmann.ac.il/report/2015/027/revision/1/download/#page=21) remain open.

## Proof and related work

For $h\ge2D$, [Quadratic tests of random local functions](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/8be5d4a6b2becd440bdcd88c2e5a9cf1aa1eb049/papers/boolean-quadratic-tests/main.pdf) already gives the criterion for $1\le\tau<2D$ and a sufficient bound of $n^D/\lceil\log n\rceil^{100d}$ for $\tau\ge2D$, where $d$ is the arity. Theorem A reaches every $m=o(n^D)$ at $\tau=2D$ and a positive fraction of $n^D$ for $\tau>2D$.

[Two sharp thresholds for quadratic tests of random local functions](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/74) treats at least four disjoint products and at least four parity bits for $m=o(n^2)$. Theorem B here includes three products. Theorem C refines the dimension bound in Proposition 5.2 of that paper by counting dependencies among the occupied quartic coefficients.

Section 1.2 compares the test model with parity tests, low-degree real statistics and independent sources. Sections 3–4 construct short representations of most output coordinates, uniformly over small sets of fixed seed positions. Section 4 relates the tree calculation to parallel peeling and minimum rearrangements in XORSAT. Sections 5–6 use the simultaneous constraints on partitions of a $2D$-set to control the rank of the quadratic test. In the disjoint case both blocks of a mixed partition must contribute. This gives the squared probability in Theorem B. Sections 7–8 bound the remaining phases and sum their Fourier contributions.

## Reproduction

Run these commands in this directory with Python 3.10 or later and a TeX installation with pdfLaTeX, Latin Modern and Charter. The Python program uses only the standard library.

```sh
python3 -I -B density_check.py > actual.txt
diff -u density_results.txt actual.txt
for pass in 1 2 3
do
  pdflatex -interaction=nonstopmode -halt-on-error main.tex || exit 1
done
```

The program uses rational bounds for the recursion, the duplicate counts and the full rank estimates. It compares the quartic rank before and after the deletions on 6,245 exhaustive cases and 192 additional samples with a fixed seed. It also reproduces the earlier certificates and checks the local coefficient identities, phase biases and projections. The limiting probability estimates rely on mathematical proofs in the paper. These proofs have not been formalised in Lean.

The manuscript includes the repository's [AI assistance statement](../../RESEARCH.md#credits).
