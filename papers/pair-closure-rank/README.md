# The rank of the pairwise closure

**Kernel R** · Research preprint for review · 16 December 2026

[Paper (PDF, 15 pages)](closure.pdf) · [LaTeX source](closure.tex) · [Finite checks](check_closure.py) · [Expected output](expected.txt) · [Prior work](prior-work.md) · [Search log](searches.csv)

A table contains distinct rows with entries 0, 1 or 2. Accept a new row if, for every two columns, that pair of values appears together somewhere in the table. The set of all accepted rows is the **pairwise closure**.

**Which linear equations of the observed table still hold after recombination?**

[Theorem 1](closure.pdf#page=1) gives a promise problem over $\mathbb F_3$ for every fixed observation size $t\ge2$. The input is just the table. Every joint frequency on at most $t$ columns already equals its exact frequency under the uniform law on the whole closure. Each row has weight one. No row is repeated.

Let $N$ be the number of columns and $N-d$ the rank of the observed rows. Here $d=\Omega_t(N)$ and every nonzero equation of the observed rows has support $\Omega_t(N)$. It is NP-hard to distinguish these two cases.

| Property | Preservation | Full rank |
| --- | --- | --- |
| Rank after recombination | $N-d$ | $N$ |
| Nonzero equations that survive | All $3^d-1$ | None |
| Fraction of accepted rows in the observed span | 1 | At most $2^{-\Omega_t(N)}$ |

The marginal promise compares each input **with its own closure**. The distributions of two different input tables may differ. The exact joint distribution of *all* equation values on a random accepted row is independent of every observation on at most $t$ columns. In the full-rank case, all $3^d$ value vectors occur.

## An example you can enumerate

Use the 81 common solutions of

$$
x_1+x_2-x_3-x_4=0,\qquad x_3-x_4+x_5-x_6=0.
$$

Every triple of columns has the uniform distribution. All 729 rows of length six are admitted. Each prescribed triple on three fixed columns occurs 3 times before recombination and 27 times after it. Both frequencies are $1/27$. The rank goes from four to six.

A second example uses every row $(x,y,z,u,v,x+y+z+uv)$. Recombination gives 729 rows from 243 and the rank stays six. The checker exhausts both examples. They illustrate the distinction between adding rows and gaining dimensions. The general hardness result needs the graph reduction.

## Proof guide

1. [Pages 3–4](closure.pdf#page=3) construct a sparse ternary matrix with a kernel of linear dimension and linear minimum distance. A single 3-colorability instance decides whether the terminal words stay in its row space or range over the entire space.
2. [Pages 5–8](closure.pdf#page=5) adapt the equal-count switch of [Uniform marginals of proper 3-colorings](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/62d9e4c58b90580f3ce14ed249e46339effca4f8/papers/uniform-coloring-marginals/marginals.pdf#page=7). All auxiliary positions count as observations. The new checker contains the switch data and local tests.
3. [Pages 9–10](closure.pdf#page=9) replace the easy family of colorings by a deterministic set of $O_t(N^{3t+1})$ distinct rows. Small linear spaces reproduce the required distributions of random digits. Disjoint translates retain prescribed witnesses for the rank.
4. [Page 11](closure.pdf#page=11) eliminates the graph from the input. Joining the pair projections recovers exactly the proper colorings. [Page 12](closure.pdf#page=12) shows why the real affine span is always preserved by exact pair frequencies. It also gives a sample size lower bound.
5. [Theorem 6, pages 13–14](closure.pdf#page=13) gives an explicit family in the preservation case. Deriving any one of the nonzero equations from the pair constraints needs degree $\Theta_t(N)$ in polynomial calculus, even with every valid equation on at most $t$ positions granted as an axiom.

## Reproduction

Run in this directory with Python 3.10 or later and assertions enabled.

~~~sh
python3 -B check_closure.py > actual.txt
diff -u expected.txt actual.txt
~~~

The checker uses only the standard library. It exercises the finite graph pieces, sampling over three prime fields, prescribed rows, 180 terminal coset projections and 14,580 choices of a word and a triple to retain. The full expander construction has very large fixed constants. The checker tests finite components and examples. It does not construct an asymptotic hardness instance or verify the general lower bound.

To rebuild the paper with TeX Live and Latin Modern, run

~~~sh
pdflatex -no-shell-escape -halt-on-error closure.tex
pdflatex -no-shell-escape -halt-on-error closure.tex
pdflatex -no-shell-escape -halt-on-error closure.tex
~~~

## Review and scope

The main review points are the distance argument on page 3, the bounded digit dependencies and retained rows on pages 9–10, and the extension of partial source assignments on page 14. The proof is awaiting independent review. There is no Lean formalization or priority claim. The proof-system bound is specific to polynomial calculus, and P versus NP remains open.

Nicolas Breuillaud coordinates Kernel R and sets its research priorities. ChatGPT (OpenAI) developed the construction, proof, checker and manuscript from the proposed span question.
