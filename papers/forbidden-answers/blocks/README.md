# Can we keep just the yes/no answer?

[Exact checks](check.py) · [Expected output](expected.txt) · [Nested products](depth.md)

A tempting shortcut in the [OpenAI interpolation argument](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/main_full_version.tex) is to ask for much less than an exact count. Can a short sum of products on small disjoint groups at least preserve **which inputs admit a witness**? Allow cancellation, change the groups in every term and give each accepted input any nonzero value.

Even a path with $n$ inputs requires exponentially many scalar terms in $n/b$ when each group has at most $b$ inputs. The path itself is easy. This makes it possible to isolate the cost of the representation.

## The test

On a path with $n$ vertices, input bit $x_i$ tells us whether we may use vertex $i$. Can we cover every edge using permitted vertices? Taking all permitted vertices works whenever any choice works, so the answer is

$$
D_n(x)=\bigwedge_{i=1}^{n-1}(x_i\lor x_{i+1}).
$$

This is an existence test on the witness $z$ with requirements $z_i\le x_i$ and $z_i\lor z_{i+1}$. A single scan of the permissions decides it. Over any field, multiplying $1-(1-x_i)(1-x_{i+1})$ over the edges also works. Adjacent factors share a variable.

## What fails with disjoint groups

Over any field $K$, let $H(x)\ne0$ exactly when $D_n(x)=1$. Consider an expression

$$
H(x)=\sum_t L_t\left(\prod_{B\in\pi_t} f_{t,B}(x_B)\right).
$$

Each $\pi_t$ partitions the coordinates into $g_t$ nonempty blocks. Block functions are arbitrary. They take values in a commutative unital $K$-algebra of finite dimension $d_t$, with a linear readout $L_t$ to $K$. Ordinary scalar terms have $d_t=1$. A product of Taylor series modulo $z^J$ has $d_t=J$.

**Bound proposed for review.** Write $\beta=26/27$. Then

$$
1\le\sum_t d_t\,\beta^{g_t-1}.
$$

With at most $b$ coordinates per block, total dimension is at least $(27/26)^{\lceil n/b\rceil-1}$. For $n=2^{20}$ and $b=20$ this exceeds $2^{2854}$. The script evaluates this bound analytically. The largest enumeration uses ten inputs.

The order of the exponent is attainable on the path. Fix every $(b+1)$st bit and sum over its values. Each choice gives singleton pin indicators and independent intervals of at most $b$ remaining bits, with the adjoining pins known. This takes $2^{\lfloor n/(b+1)\rfloor}$ scalar products. Charging for both the total dimension and the largest full block table gives a minimum cost $2^{\Theta(\sqrt n)}$ up to polynomial factors. Indeed the lower bound is the maximum of $2^b$ and the dimension bound, and the construction can take $b$ near $\sqrt n$.

## Proof by a random restriction

**One distribution for all terms.** Draw $n+1$ independent bits, each one with probability $1/3$. Select edge $i$ when the three bits starting at $i$ spell $100$. Two selected positions differ by at least three. The selected edges therefore form an induced matching $M$. Write $I_i$ for the selection indicator and $p=4/27$ for its mean. Independently orient each selected edge by a fair coin. Fix all unmatched coordinates to one.

The remaining function gives a square matrix. The row bits are the first endpoints. The column bits are the complements of the second endpoints, in the same edge order. An entry must be nonzero exactly when the row contains the column coordinatewise. Ordering by binary value gives a triangular matrix with nonzero diagonal, even with arbitrary accepted weights. Its rank divided by $2^{|M|}$ is always one.

**Rank of one term.** Suppress $t$. If block $B$ has $a_B$ row and $b_B$ column coordinates, split its table into at most $2^{\min(a_B,b_B)}$ row-times-column products by selecting the smaller side with indicators. Commutativity lets us collect all row factors and all column factors. Each resulting matrix $L(u_{\rm row}v_{\rm col})$ has rank at most $d$ by expanding $u_{\rm row}$ in a basis. Consequently the normalized rank of the term is at most

$$
d\,2^{-\frac12\sum_B |a_B-b_B|}.
$$

**Changing partitions.** For this term only, contract the path vertices in each block. Ignore loops and choose a spanning tree $T$ of the connected quotient, retaining one original edge per tree edge. The selected tree edges form a forest. Condition on $M$ and the orientations outside that forest.

Drop the imbalance factor at each root, bounding it by one. Average the forest edges **from roots toward leaves**. When averaging the edge to a child, its parent's factor has already been removed. Only the child's factor still depends on that coin. For every integer $h$ its average is

$$
\frac{2^{-|h+1|/2}+2^{-|h-1|/2}}2\le\frac34.
$$

This removes the child's factor in turn. The conditional expected normalized rank is at most $d(3/4)^{|M\cap T|}$.

**The edges are dependent.** For any fixed $0\le c_i\le1$,

$$
\mathbb E\prod_i(1-c_i I_i)\le\prod_i(1-pc_i).
$$

To see this, write $A$ for all factors before the last index $j$. When $I_j=1$, the two previous indicators vanish. All factors through $j-3$ are independent of $I_j$. Dropping the last two factors increases $A$, so $\mathbb E[AI_j]\ge p\mathbb E[A]$. Remove one index at a time. Taking $c_i=1/4$ on $T$ and zero elsewhere gives the factor $\beta^{g-1}$. Apply rank subadditivity before averaging. Each term can choose its own tree because the random restriction never depended on the tree.

## Scope of the test

In the clause-product presentation of the [OpenAI preprint, Sections 2.1–2.8](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/main_full_version.tex), fix an interpolation point, the two inclusion-exclusion sets and a tuple of group measurements. Each group's test of its own measurement, its pins and its local factors can be combined into one block function. Taylor extraction and interpolation are linear readouts. Before summing over assignments this gives the displayed form if one explicitly lists those choices. The recovery identity there applies pointwise by the same degree bound on each assignment. In particular, with $J$ coefficients per point the truncated products are charged dimension $J$, without expanding them into scalar products.

The inequality charges the resulting list. It does not lower-bound a computation that shares or contracts the list implicitly, changes representation during preprocessing, or only preserves **one aggregate** after summation. A yes/no answer for every permission vector is a stronger requirement than one bit for a fixed instance. In particular this is no obstruction to the full tensor contraction result or to general Boolean computation.

[Dias and Lima, Sections 5–9](https://arxiv.org/abs/2611.00517) analyze a different cost model for clause-product interpolation, including easy paths. The restriction and rank argument here follows the approach of [Chillara, Limaye and Srinivasan, Section 4](https://arxiv.org/abs/1710.05481) with a path and arbitrary nonzero weights on accepted inputs. No priority claim is intended.

## Reproduce

Run in this directory with Python 3.10 or later and assertions enabled.

~~~sh
python3 -B check.py > actual.txt
diff -u expected.txt actual.txt
~~~

The script compares the decision with direct witness counts, checks the triangular minors with sample weights over three fields, and averages the rank bound exactly over every partition through ten coordinates. It separately checks the subset estimate in the [depth argument](depth.md). The finite checks exercise the proof steps. The general claims rely on the arguments above and in the linked note.
