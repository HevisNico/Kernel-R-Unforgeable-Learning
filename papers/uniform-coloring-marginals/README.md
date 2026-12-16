# Uniform marginals of proper 3-colorings

**Kernel R** · Research preprint for review · 16 December 2026

[Paper (PDF, 12 pages)](marginals.pdf) · [LaTeX source](marginals.tex) · [Python checks](check_marginals.py) · [Expected output](expected.txt) · [Prior work](prior-work.md) · [Search log](searches.csv)

Pick a proper coloring of a graph uniformly. Now repeat the experiment using only colorings satisfying a particular linear equation. **Can every small group of vertices have exactly the same joint distribution in the two experiments?**

[Theorem 1](marginals.pdf#page=1) constructs triangle-free graphs where the answer is yes. This strengthens the [earlier result on sets of possible observations](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/e39372590f92026b97a242d86048eef050974c8d/papers/local-coloring-profiles/profiles.pdf) to equality of probabilities. Every vertex counts, including the ones used to verify the equation.

## The two experiments

Let $G$ have $a$ connected components and $Z$ proper 3-colorings with labeled colors. On $2k$ independent terminals in the new graph $H$, define

$$
\sigma(f)=\sum_{i=1}^{k}(f(x_i)-f(y_i))\quad\text{over }\mathbb F_3.
$$

Write $\mu$ for the uniform law on all proper colorings of $H$ and $\mu_c$ for its conditional law at sum $c$, when attainable. For any chosen $1\le t<2k$, the graph satisfies

$$
\mu(\sigma=0)=\frac{3^a}{3^a+2Z},\qquad
\mu_c|_S=\mu|_S=\mu_0|_S\quad (|S|\le t).
$$

For example, take $G$ to be $K_4$ with one edge removed and choose $k=2,t=3$. The probabilities of sums 0, 1 and 2 are 20%, 40% and 40%. After observing **any feasible triple** in $H$, these probabilities are still 20%, 40% and 40%.

## What follows

- For each fixed $t\ge2$ the rank decision remains NP-hard with every exact marginal through order $t$, a full witness for each positive entry and $N-1$ independent colorings. These are normalized probabilities for the given graph. The total number of colorings is not supplied.
- Attaching leaves to the input gives a family where the zero-sum event has exponentially small probability in $N$. An efficient exact sampler for $\mu_0$ still reproduces every local distribution of $\mu$ through the chosen fixed order.
- In the separate regime $t=2k-1$ with $Z>0$, any real polynomial in the color indicators strictly separating sum zero from the other sums on the coloring domain needs degree at least $2k$. Reading the terminal word gives a matching upper bound.

[Page 2](marginals.pdf#page=2) gives the reductions and distinguishes these parameter choices. Computing one table entry takes $2^{O(s)}N^{O(1)}$ time for an observation of size $s\le t$. Listing all entries is polynomial for fixed $t$.

## Proof guide

1. [Pages 3–5](marginals.pdf#page=3) encode the source constraints with additive shares and arrays of trits. Small graph checks have a unique completion for each legal input once the palette is fixed. Every source assignment has the same number of lifts.
2. [Page 6](marginals.pdf#page=6) gives a bijection. Changing one unobserved share per value and one unobserved row per array absorbs changes of the source assignment. This preserves the observed positions in both directions.
3. [Pages 7–9](marginals.pdf#page=7) give a switch with exactly 25,600,000,000 completions when active and legal, and 4,299,816,960,000 when inactive, independent of the data. A nine-vertex graph activates exactly one copy. These counts preserve the uniform law.
4. [Pages 10–12](marginals.pdf#page=10) transfer the law to every auxiliary position, compute exact probabilities, and prove the rank and pair assertions. Every legal two-vertex prescription extends.

## Reproduction

Run in this directory with Python 3.10 or later and assertions enabled.

~~~sh
python3 -B check_marginals.py > actual.txt
diff -u expected.txt actual.txt
~~~

The checker uses the standard library. It enumerates the seven switch pieces, checks all 81 boundaries, verifies the ranks over the three-element field and tests agreement for private positions with either one or two data coordinates shared. It also checks 198 small array histograms, 7,056 positive counts by linear elimination and 144 reversible changes on the triangle source. The large graph is tested through its components. The checker does not enumerate its full coloring set or implement a general marginal solver.

Use TeX Live with Latin Modern to rebuild the PDF.

~~~sh
pdflatex -no-shell-escape -halt-on-error marginals.tex
pdflatex -no-shell-escape -halt-on-error marginals.tex
pdflatex -no-shell-escape -halt-on-error marginals.tex
~~~

## Scope and review

The proof is self-contained with respect to the preceding Kernel R preprints. Please check the treatment of observed cells versus column calculations, the switch multiplicities and the conditioning in the marginal algorithm. The manuscript awaits independent review. There is no Lean formalization or priority claim. These results leave P versus NP open.

Nicolas Breuillaud coordinates Kernel R and sets its research priorities. ChatGPT (OpenAI) developed the construction, proof, checker and manuscript from the proposed span question.
