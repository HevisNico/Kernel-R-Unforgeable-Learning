# One missing pair in a 3-coloring

**Kernel R** · Research preprint for review · 16 December 2026

[Paper (PDF, 17 pages)](pair.pdf) · [LaTeX source](pair.tex) · [Finite checks](check_pair.py) · [Expected output](expected.txt) · [Prior work](prior-work.md) · [Search log](searches.csv)

Two vertices $C,D$ have the same $k$ neighbors and are nonadjacent. They have the same color in every row of a supplied table. **Can they ever differ?**

Every row is a genuine proper 3-coloring. An observer can read any set of at most $t$ vertices except a set containing both $C$ and $D$. This includes auxiliary vertices. Compare two promises about the observations.

| What the table gets right | Polynomial-time decision | NP-hard to decide whether a disagreement exists |
| --- | --- | --- |
| Which tuples occur | $k\le t$ | $k>t$ |
| Exact frequencies among all proper colorings | $k\le 2\lfloor t/2\rfloor+1$ | $k>2\lfloor t/2\rfloor+1$ |

The results concern fixed $k\ge1$ and $t\ge2$. The reductions supply a polynomial-size table of distinct, equally weighted rows of rank $N-1$ over $\mathbb F_3$. The graph is triangle-free. Every legal pair of colors away from $CD$ already occurs. The table identifies the two identical columns and recovers the graph by joining columns that differ in every row. Each table describes its own graph.

## Why three neighbors differ from four

Let $p$ be the probability of disagreement under the uniform law on all proper colorings with labeled colors. If the neighbors use two colors, both endpoints must take the third. If all neighbors agree, each endpoint independently chooses between the other two. Thus $p$ is half the probability of a monochromatic neighborhood.

With three neighbors, let $Y$ count differently colored pairs among them. It is either 0 or 2, so the exact pair frequencies give

$$
p=\frac12-\frac14\mathbb E Y.
$$

At four neighbors two experiments have the same frequencies on all 36 nonempty allowed sets through order three. Within a split choose a labeled word uniformly and give the endpoints independent uniform colors from the unused ones.

| Split on the four neighbors | Experiment 0 | Experiment 1 |
| --- | --- | --- |
| All four alike | 0 | $1/4$ |
| Three and one | 1 | 0 |
| Two and two | 0 | $3/4$ |
| Probability that $C,D$ differ | 0 | $1/8$ |

[Page 2](pair.pdf#page=2) gives the estimate $7/16-\mathbb E Y/8$ with error at most $1/16$. For $t=2$ or $3$, any fixed smaller worst-case additive error would imply P = NP, even for an algorithm reading the whole graph. In the table model, scanning for a monochromatic neighborhood decides $p=0$ versus $p\ge1/8$. Replacing $1/8$ by any fixed positive smaller threshold makes the distinction NP-hard.

## Proof guide

1. [Theorem 1 and pages 2–5](pair.pdf#page=1) give the sharp additive error $E_{k,t}/2$. Here $E_{k,t}$ is the best uniform error of a degree-$\lfloor t/2\rfloor$ polynomial for the indicator of zero on the nodes $j(k-j)$, $0\le j\le\lfloor k/2\rfloor$. Interpolation produces an approximant and a pair of rational laws with matching moments.
2. [Pages 6–10](pair.pdf#page=6) make the second law available exactly when a source graph is 3-colorable. The entry counts divide by the number of ordered endpoint choices. A reversible change of shares and array rows preserves the observations inside the auxiliary computations. The switch counts are from [Uniform marginals of proper 3-colorings](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/62d9e4c58b90580f3ce14ed249e46339effca4f8/papers/uniform-coloring-marginals/marginals.pdf#page=7).
3. [Pages 11–13](pair.pdf#page=11) keep the neighborhood size exactly $k$ and the supplied rank exactly $N-1$. The sampling argument adapts [The rank of the pairwise closure](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/d8fb8a81cefa33dc4fe39db5ec309fa697e3b496/papers/pair-closure-rank/closure.pdf#page=9). The algorithm can output the table without counting the source colorings.
4. [Theorem 7, page 14](pair.pdf#page=14) changes the two word laws to compare sets of tuples. The first hard neighborhood size becomes $t+1$.
5. [Theorem 8, pages 15–16](pair.pdf#page=15) concerns a proof of $C=D$ in polynomial calculus over $\mathbb F_3$. For $k>t$ some families need degree linear in $N$ even with every valid polynomial equation on allowed sets. At $t=2,k=3$ this holds alongside the exact probability formula above. The proof system receives identities on individual rows. The formula uses averages across rows.

## Reproduction and scope

In this directory with Python 3.10 or later and assertions enabled, run

~~~sh
python3 -B check_pair.py > actual.txt
diff -u expected.txt actual.txt
~~~

The standard-library checker uses rational arithmetic. It tests 275 parameter pairs through $k=22$, the laws on four, five, six and eight neighbors, the support boundary through $k=8$ and the finite graph and sampling components. For the graph test, add two nonadjacent twins with the first $k$ vertices as neighbors to each simple graph on five labeled vertices for $1\le k\le5$. Of the 5,120 graphs, 3,805 are colorable. The checker enumerates their 245,628 proper colorings.

To rebuild the PDF with TeX Live and Latin Modern, run

~~~sh
pdflatex -no-shell-escape -halt-on-error pair.tex
pdflatex -no-shell-escape -halt-on-error pair.tex
pdflatex -no-shell-escape -halt-on-error pair.tex
~~~

The constants in the reduction can be large. The checker tests components and examples. It does not instantiate the entire reduction or certify the general proof. Review is especially useful for the endpoint multiplicities on page 6, the recovery of the neighborhood on pages 11–13 and the partial assignments on page 16. The preprint awaits independent review. There is no Lean formalization or priority claim. P versus NP remains open.

Nicolas Breuillaud coordinates Kernel R and sets its research priorities. ChatGPT (OpenAI) developed the proof, checker and manuscript from the proposed question.
