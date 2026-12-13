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

Take the XOR of $a$ parity bits and $b$ disjoint products of two more bits each. All slots are distinct. For $a=4$ and either $b=3$ or $b=4$, the exact criterion is $m=o(n^2)$. For any fixed $a\ge 5$ the following bounds apply.

| Products | Gap tends to zero | Gap at least $1/4$ with high probability |
| --- | --- | --- |
| 3 | $m\le 0.217n^2$ | $m\sim 0.284n^2$ |
| 4 | $m\le 0.19n^2$ | $m\sim 0.288n^2$ |

This includes $m=\lfloor n^2/10\rfloor$ with four products. At $m\sim 0.191n^2$ the recursion in Theorem B no longer certifies convergence for that example. Its failure gives no lower bound on the gap. The sharp constants and the general classification in [Applebaum's Question 4.11](https://eccc.weizmann.ac.il/report/2015/027/revision/1/download/#page=21) remain open.

## Proof and related work

For $h\ge2D$, [Quadratic tests of random local functions](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/8be5d4a6b2becd440bdcd88c2e5a9cf1aa1eb049/papers/boolean-quadratic-tests/main.pdf) already gives the criterion for $1\le\tau<2D$ and a sufficient bound of $n^D/\lceil\log n\rceil^{100d}$ for $\tau\ge2D$, where $d$ is the arity. Theorem A reaches every $m=o(n^D)$ at $\tau=2D$ and a positive fraction of $n^D$ for $\tau>2D$.

[Two sharp thresholds for quadratic tests of random local functions](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/74) treats at least four disjoint products and at least four parity bits for $m=o(n^2)$. Theorem B here includes three products. The upper obstructions in the table use Proposition 5.2 of that paper. Section 9 gives the argument and both numerical calculations.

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

The checks use exact arithmetic for the density certificates and test finite instances of the combinatorial and algebraic steps. The probabilistic arguments are mathematical proofs in the text and have not been formalised in Lean.

The manuscript includes the repository's [AI assistance statement](../../README.md#origin-ai-assistance-and-license).
