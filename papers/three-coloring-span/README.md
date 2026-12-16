# The last dimension of the 3-coloring span

**Kernel R** · Research preprint for review · 16 December 2026

[Paper (PDF, 9 pages)](span.pdf) · [LaTeX source](span.tex) · [Finite checks](check_span.py) · [Expected output](expected.txt) · [Prior work](prior-work.md) · [Search log](searches.csv)

A graph has $N$ vertices. You are given $N-1$ independent proper 3-colorings over $\mathbb F_3$, plus a coloring extending each legal prescription on each pair of vertices. **Is there a coloring outside the supplied span?**

[Theorem 1 and Corollary 2](span.pdf#page=1) prove NP-completeness even on triangle-free graphs. If a nonzero linear identity holds, it is unique up to scaling and has support $\Theta(N)$. The proof gives an efficient extension for any assignment on a proper subset of the support. All these witnesses are available without deciding the source instance.

## What the observer receives

Let $G$ have $n$ vertices and $m$ edges. Choose $k=n+m+2$ and label $2k$ independent terminals of the new graph $H$ by $x_i,y_i$. The only candidate identity is a multiple of

$$
\sigma(f)=\sum_{i=1}^{k}(f(x_i)-f(y_i))=0.
$$

| Property of $H$ | $G$ is 3-colorable | $G$ is not 3-colorable |
| --- | --- | --- |
| Assignments on the terminals that extend | All | Exactly those of sum zero |
| Rank of the supplied list | $N-1$ | $N-1$ |
| Rank of all proper colorings | $N$ | $N-1$ |
| Every legal pair extends, including auxiliary vertices | Yes | Yes |
| Every projection of the supplied span to fewer than $2k$ coordinates is full | Yes | Yes |

The last row concerns a linear span. Arbitrary assignments of actual colors need not extend on larger sets of auxiliary vertices.

## Proof guide

1. [Pages 2–3](span.pdf#page=2) compute the sum with ternary equations. Two endpoint triangles per source edge turn a nonzero sum into a proper coloring of $G$.
2. [Pages 3–4](span.pdf#page=3) give a 13-vertex graph that enforces an inequality when its selectors agree. A finite table checks single-coordinate changes, pair agreements and two switches sharing a vertex.
3. [Pages 5–6](span.pdf#page=5) use three copies with shared terminals. At least one copy enforces all its edges. The others supply the remaining linear directions. Theorem 4 applies more generally to any independent terminal set whose pair prescriptions extend.
4. [Pages 7–8](span.pdf#page=7) transfer [Lauria and Nordström, Theorem 3.7](https://arxiv.org/pdf/2306.00125) to a **satisfiable** system. For an explicit family the only possible nonzero linear identity up to scale takes degree $\Theta(N)$ to derive from the ternary field and edge equations in polynomial calculus.

The question grew out of [retaining an equality between two choices](../../learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/retained-bit/EXCLUSIONS.md#4-retaining-a-relation-across-a-failed-trial). The proofs here concern graph colorings. A separate argument would be needed to obtain the same full-span statement for M2 writer variables.

## Reproduction

From this directory, with Python 3.10 or later and assertions enabled, run

~~~sh
python3 -B check_span.py > actual.txt
diff -u expected.txt actual.txt
~~~

The checker uses the standard library. It enumerates all $3^{13}$ assignments to the switch. It also builds both full example graphs, generates 4,096 zero-sum colorings per graph with a fixed seed, checks their ranks by elimination over $\mathbb F_3$, and examines every pair of columns. A successful finite run verifies the listed witnesses. The deterministic polynomial construction in the proof does not depend on sampling.

| Source | Vertices of $H$ | Unordered pairs tested | Supplied rank | Rank witnessed |
| --- | ---: | ---: | ---: | ---: |
| $K_4$ minus an edge | 3,137 | 4,918,816 | 3,136 | 3,137 |
| $K_4$ | 3,419 | 5,843,071 | 3,418 | 3,418 |

To rebuild the self-contained paper with a TeX Live installation and Latin Modern fonts, run

~~~sh
pdflatex -no-shell-escape -halt-on-error span.tex
pdflatex -no-shell-escape -halt-on-error span.tex
~~~

## Scope and review

The results are proposed proofs with a finite verification for Lemma 3. They have not been independently reviewed or formalized in Lean. The degree bound is for the stated polynomial calculus rules. It gives no unrestricted running-time lower bound and does not resolve P versus NP.

Especially useful checks are the shared-data case of Lemma 3, the mixed pairs on page 6 and the local substitution on page 8. The [literature note](prior-work.md) gives the scope of the comparison.

Nicolas Breuillaud coordinates Kernel R and sets its research priorities. ChatGPT (OpenAI) developed the construction, proofs, checker and manuscript from the proposed span question.
