# Local observations and the 3-coloring span

**Kernel R** · Research preprint for review · 16 December 2026

[Paper (PDF, 10 pages)](profiles.pdf) · [LaTeX source](profiles.tex) · [Python checks](check_profiles.py) · [Expected output](expected.txt) · [Prior work](prior-work.md) · [Search log](searches.csv)

Suppose an observer knows every possible coloring on each small group of vertices. For every tuple that occurs, the observer even has a full coloring that displays it. **Can these witnesses still miss a linear dimension?**

Yes. [Theorem 2 and Corollary 3](profiles.pdf#page=2) give an NP-hard rank decision for every fixed observation size $t\ge 2$. The graph is triangle-free, has $N$ vertices and comes with $N-1$ independent colorings over $\mathbb F_3$. Every legal pair extends. The additional tables include auxiliary vertices, even ones inside the tests that select which copy of the graph is active.

## What changes after the pair result?

[The earlier paper](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/98c83a33287ac551512752ee09b3ae416fe1a63b/papers/three-coloring-span/span.pdf) showed that the **linear span** projects fully on small sets and that every legal pair occurs in an actual coloring. This paper compares the **sets of tuples realized by actual colorings**. Such sets can exclude some triples, for example three different colors on the leaves of a star.

Let $G$ be the input to 3-colorability. On $2k>t$ independent terminals in the constructed graph $H$, write

$$
\sigma(f)=\sum_{i=1}^{k}(f(x_i)-f(y_i)).
$$

| What can be determined in $H$? | $G$ is 3-colorable | $G$ is not 3-colorable |
| --- | --- | --- |
| Sums possible before any observation | 0, 1, 2 | 0 |
| Sums possible after **any feasible observation on at most $t$ vertices** | 0, 1, 2 | 0 |
| Rank of the supplied colorings, including the table witnesses | $N-1$ | $N-1$ |
| Rank of all proper colorings | $N$ | $N-1$ |

Each column concerns one graph and its own feasible observations. The two graphs need not have identical tables. No distribution on colorings is assumed.

## Three choices of parameters

- For fixed $t$, the reduction writes all projection tables and the associated witnesses in polynomial time. With $k=n+m+t+2$ the potential equation has support linear in $N$.
- For $t=\Theta(\log N)$, the construction gives a polynomial-time procedure for **one query**. The full table may be much larger.
- For $t=2k-1$, if all sums occur, even an adaptive observer of an unknown coloring needs $2k$ different positions to exclude one value of the sum with certainty. Reading the terminals achieves that bound. The cost of the general query procedure is exponential in the observation size.

## Proof guide

1. [Pages 3–4](profiles.pdf#page=3) use $r$ rows and $r+1$ copies of the input graph. A row releases one copy. At least one copy enforces all the input constraints. The proof records which rows preserve pins inside chains and uses spare rows to release the affected copies.
2. [Pages 5–6](profiles.pdf#page=5) solve the remaining interval requests with a dynamic program. Observing $s$ positions adds a condition on at most $s$ terminal coordinates. Those coordinates depend only on the observed positions. The proof includes observations inside the final switches.
3. [Page 7](profiles.pdf#page=7) uses the accumulator and the span and pair properties of [the preceding construction, Theorem 4](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/98c83a33287ac551512752ee09b3ae416fe1a63b/papers/three-coloring-span/span.pdf#page=5). That result is a dependency awaiting independent review. This directory builds independently.
4. [Pages 8–9](profiles.pdf#page=8) grant polynomial calculus **every valid equation on fewer variables than the unique linear identity up to scale**. For one explicit family, the identity has support $\Theta(N^{1/4})$ and requires degree $\Omega(N^{1/2})$. The proof uses [Lauria and Nordström, Theorem 3.7](https://arxiv.org/pdf/2306.00125) and checks that every substituted local observation extends despite the absence of a full coloring of the source.

## Reproduction

From this directory, with Python 3.10 or later and assertions enabled, run

~~~sh
python3 -B check_profiles.py > actual.txt
diff -u expected.txt actual.txt
~~~

The standard-library checker enumerates the link and switch graphs from their edges. It compares interval scheduling with exhaustive search on 25,088 cases, exercises 800 changes of records and checks 292 partial-source repairs. It constructs sample witnesses for $k=2,t=3$ by using one verified template per repeated block type. This accounts for all edge occurrences without storing tens of millions of vertices. The tests sample two triples in the large examples. They do not exhaust all observations, implement a general rank solver or certify the asymptotic proof.

To rebuild the paper with TeX Live and Latin Modern, run

~~~sh
pdflatex -no-shell-escape -halt-on-error profiles.tex
pdflatex -no-shell-escape -halt-on-error profiles.tex
~~~

## Review and scope

The main checks are the available rows in Lemma 4, shared terminal consistency across active copies on page 6, and the step from source assignments to genuine local observations on page 9. There is no Lean formalization or claim of priority. Polynomial calculus degree bounds apply to those proof rules. P versus NP remains open.

Nicolas Breuillaud coordinates Kernel R and sets its research priorities. ChatGPT (OpenAI) developed the construction, proofs, checker and manuscript from the proposed span question.
