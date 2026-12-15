# Quadratic bias without exact relations in random local functions

**Nicolas Breuillaud** · 13 December 2026

[Paper (PDF, 17 pages)](main.pdf) · [LaTeX source](main.tex) · [Exact checks](joint_check.py) · [Recorded output](joint_results.txt)

Each of $m$ outputs applies a fixed Boolean predicate to an independent ordered list of distinct positions in one uniform $n$-bit seed. After seeing all the lists, a test may use every output. Write $D_k$ for the largest absolute acceptance gap from uniform over output polynomials of degree at most $k$ over $\mathbb F_2$.

## An optimal quadratic on six outputs

Consider the parity of three bits plus $b\ge3$ disjoint products of pairs, all on distinct slots. Put $u=2^{-2b}$. If $n^{3/2}=o(m)$ and $m=o(n^2)$, Theorem A gives, with high probability,

$$
D_1=\frac{u}{2},\qquad D_2=\frac{3u-u^3}{4}.
$$

Choose three pairs of rows. Within each pair, match the unordered triple of parity positions. With high probability the three pairs can be chosen with no further overlaps. Form each output XOR and take the majority of the three results. Majority is quadratic on three bits. Section 5 proves that no quadratic using any number of outputs does better. For three products the two gaps are $1/128$ and $12287/1048576$.

No nonconstant quadratic is constant on the image in this range. Linear tests already have a nonvanishing gap here. [When parity tests miss quadratic relations](../parity-threshold-quadratic-relations/README.md) gives a different example with $D_1\to0$ and $D_2\to1/2$.

## The two limiting distributions

- **At the Walsh threshold**, Theorem B treats $m\sim cn^{\tau/2}$ under the rank and support estimates of Section 2. Here $\tau$ is the least weight of a mask with a nonzero Walsh coefficient for the sign of the predicate. Connected pairings of minimum masks have independent Poisson limits. When every squared Walsh coefficient is at most $1/64$, the three largest resulting biases determine the optimal quadratic gap.
- **At positive quadratic density**, Theorem D gives a second law for three parity bits and three or four products. For $m\sim cn^2$ in the certified range below, the quadratic gap has a limiting distribution on at most six values. Four Poisson counts determine the joint law of both optima. An optimal quadratic still needs at most six outputs with high probability.

## Density bounds

Sections 6 and 7 track simultaneous constraints when several product columns have the same unique owner. For disjoint quadratic products and $\tau>4$, the quadratic gap tends to zero if $\limsup m/n^2$ is at most the new sufficient coefficient. All columns in the table are coefficients of $n^2$.

| Products | Earlier sufficient coefficient | New sufficient coefficient | Earlier obstruction |
| --- | ---: | ---: | ---: |
| 3 | 0.2175834 | 0.230371 | 0.282630 |
| 4 | 0.1901824 | 0.202850 | 0.287640 |

The earlier bounds and the underlying rank and support arguments are from [Quadratic tests of random local functions at the degree bound, revision 309c61d](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/309c61de8a346d0383af47373b5e4f87fa4b3a49/papers/quadratic-tests-at-positive-density/main.pdf). Section 7 specifies which arguments are reused and where the new iteration enters. The sharp coefficients for five parity bits and the full classification in [Applebaum's Question 4.11](https://eccc.weizmann.ac.il/report/2015/027/revision/1/download/#page=21) remain open.

## Reproduction

Run the following commands in this directory with Python 3.10 or later and pdfLaTeX with Latin Modern and Charter. The program uses only the Python standard library.

```sh
python3 -I -B joint_check.py > actual.txt
diff -u joint_results.txt actual.txt
for pass in 1 2 3
do
  pdflatex -interaction=nonstopmode -halt-on-error main.tex || exit 1
done
```

The program checks the upward-rounded rational iteration and the 80 inequalities in equation (15). It compares connected pairing counts with direct enumeration on 21 sizes, checks the product formula on 133,440 tests up to complementation across eleven measures, and evaluates 213 product equality patterns and 123,814 reduced configurations of three pairs. These finite checks complement the probabilistic proofs. The proofs have not been formalised in Lean.

The manuscript reproduces the [project AI assistance statement](../../RESEARCH.md#credits).
