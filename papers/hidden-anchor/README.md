# What survives a reset with a hidden anchor?

**Kernel R** · Research preprints for review · 16–17 December 2026

[Paper (PDF, 19 pages)](reset.pdf) · [LaTeX source](reset.tex) · [Finite checks](check_reset.py) · [Expected output](expected.txt) · [Prior work](prior-work.md) · [Search log](searches.csv)

## What can one column change?

[New paper (PDF, 21 pages)](columns.pdf) · [LaTeX source](columns.tex) · [Predictor and checks](check_columns.py) · [Expected output](columns-expected.txt) · [Prior work](prior-work.md)

**What if the algorithm can use every row, including the columns that perform the hidden computation?**

The [three-reset experiment](stitch.pdf#page=1) predicts a single probability $P$ for the pairwise closure. Each supplied row satisfies $f_x+f_y+f_z=0$ modulo three. The rows span that hyperplane and give every pair frequency of the uniform closure exactly. Recombination can add a missing dimension.

The new paper encodes a verifier in a fixed table with **two possible versions of each input column**. Bit $i$ chooses the version of column $v_i$. Every other column is fixed. Even the row order is fixed. In the most restrictive construction, each whole row depends on at most one bit. This refers to variation across the family. A single bit can change many entries in its own column.

### Two distinct decision questions

| Question | Result |
| --- | --- |
| Can a deterministic polynomial-time predictor guarantee absolute error $1/8-c$ for fixed rational $0<c<1/8$? | Yes if and only if P = NP, even with one changing entry per row. |
| Is the exact probability below $3/8$? | PP-complete on promised inputs, even given the total number of closure words. This construction keeps the total fixed across all settings of a template. |

[Theorem 3, p. 5](columns.pdf#page=5) gives the two counting formulas. [Pages 16–17](columns.pdf#page=16) explain the reductions. A fixed gain detects whether **any** witness is accepted in the existence construction. Exact comparison can test whether **more than half** are accepted in a different construction. Its gap can be exponentially small.

### The nine-guard example

Nine neighbors use either two colors with counts $5+4$ or three colors with counts $6+2+1$. Uniformly permute positions and color names. The two profiles both have 16 agreeing pairs among 36. Every ordered pair of positions has the same joint law. A new common neighbor has one possible color in the first case and none in the second.

[Pages 6–7](columns.pdf#page=6) turn this observation into a choice between two groups. [Pages 8–15](columns.pdf#page=8) treat internal checks, uniform weights, rank and the construction of distinct rows without knowing an accepting witness.

### How many input bits must interact?

Let $N$ count columns and let at most $t$ choices change entries in a given row. Fix $0<\epsilon\le1/16$ and ask for error $1/8-\epsilon$.

- [Pages 3–4](columns.pdf#page=3) give a rational function of the choice bits of degree $O(\min(\epsilon N,\sqrt{t\epsilon N}))$ for every template. [Parity on page 16](columns.pdf#page=16) gives matching families. The coefficients can depend on the whole template.
- [Pages 18–19](columns.pdf#page=18) give exponential lower bounds in the number of input bits for sums of products across a balanced split and for adaptive programs reading each underlying bit once. A second lookup of the same bit through a different row is a reread.
- [Theorem 7, p. 20](columns.pdf#page=20) gives the same order as the degree bound for queries per attempt when abstention is allowed. Conditional on answering, the success probability is at least $3/4$. The chance of answering can be exponentially small. This leaves the polynomial-time problem open.

### Reproduction

The following example uses a template with four settings. Both endpoint tables are known, and a callback supplies the actual bit values. The routine returns a rational answer or Python's None on abstention.

~~~python
from fractions import Fraction
from random import SystemRandom
from check_columns import TemplatePredictor, demo_tables

tables = demo_tables()
predictor = TemplatePredictor(tables[0, 0], tables[1, 1], (7, 8), (0, 1, 2))
bits = (0, 1)
print(predictor.attempt(bits.__getitem__, Fraction(1, 16), SystemRandom().getrandbits))
~~~

In this example the common midpoint certificate suffices. The checker separately enumerates all 78,732 word and setting pairs for a single sampling trial. With uniform ternary guesses that trial passes with probability $4/9$ and gives conditional mean $1/3$. It also checks 33,924 majority comparisons and all balanced cuts on two small graphs. The code tests components and small examples. It does not construct the full asymptotic graph.

Run with Python 3.10 or later and assertions enabled. Keep the earlier checker in this directory.

~~~sh
python3 -B check_columns.py > columns-actual.txt
diff -u columns-expected.txt columns-actual.txt
pdflatex -no-shell-escape -halt-on-error columns.tex
pdflatex -no-shell-escape -halt-on-error columns.tex
pdflatex -no-shell-escape -halt-on-error columns.tex
~~~

The new proof awaits independent review. There is no Lean formalization of this manuscript. The earlier two papers and their reproduction steps follow below.

## The cost of stitching three resets

[Follow-up paper (PDF, 17 pages)](stitch.pdf) · [LaTeX source](stitch.tex) · [Predictor and finite checks](check_stitch.py) · [Expected output](stitch-expected.txt)

**Can a single probability across three resets detect an identity that holds on every supplied row and might fail when those rows are recombined?**

The [separate-address experiment](reset.pdf#page=18) gives an explicit computational question. Take a table of distinct ternary words and form its **pairwise closure** by allowing all words whose every two-column restriction occurs in the table. The closure consists of the proper 3-colorings of a triangle-free graph. We are given all pair frequencies of the uniform law on this closure through the empirical frequencies of the table. We have no sampling oracle.

Three specified columns $x,y,z$ are pairwise independent uniform trits. Every supplied row satisfies $f_x+f_y+f_z=0$ modulo three and the rows span this hyperplane. This leaves one possible missing dimension. [Page 2](stitch.pdf#page=2) states the exact promises.

Draw three independent uniform closure words $X,Y,Z$. Take two independent uniform hidden addresses $A,B$ with replacement. Condition on the stitch

$$
X_A-Z_A+Y_B-Z_B=0 \pmod 3 .
$$

Any two complete draws remain independent even given both addresses. Predict $P$, the conditional probability that $X_x+Y_y+Z_z=0$. The identity in a single word affects this population probability. One successful block cannot certify the identity.

### How much accuracy costs

| Required absolute error | Result |
| --- | --- |
| $(1-1/N)^2/8$ on $N$ columns | Deterministic polynomial time using the pair frequencies |
| $1/8-\epsilon$ for rational $0<\epsilon\le1/8$ | Deterministic time $2^{O(\epsilon N)}$ times a polynomial in the input length |
| $1/8-cN^{-\alpha}$ for fixed rational $0<c<1/8$ and $0\le\alpha<1$ | Deterministic polynomial time if and only if P = NP |
| Zero | Exact evaluation is #P-hard under polynomial-time Turing reductions |

[Theorem 1](stitch.pdf#page=2) gives these results. [Theorem 5](stitch.pdf#page=15) gives the boundary under the exponential time hypothesis (ETH). Gains over $1/8$ of order $(\log N)/N$ are attainable in polynomial time unconditionally. When $N\epsilon(N)/\log N$ tends to infinity, ETH rules out polynomial time. For eventually nonincreasing gains in that regime it also rules out time $2^{o(N\epsilon(N))}$ times a polynomial. The gain must admit a factor-two lower estimate computable in time polynomial in $N$.

### Proof guide

- [Pages 3–5](stitch.pdf#page=3) bound the possible zero-sum frequency of each triple using its pair frequencies. If the midpoint bound exceeds the target error, a small vertex cover can be read off from the same frequencies. Enumerating its color assignments gives exact counts.
- [Pages 6–10](stitch.pdf#page=6) encode a source graph in the weights of the three possible terminal sums. To make one readout informative, many vertices almost always copy $x$ or $y$. Each has a rare exception that preserves its own linear direction.
- [Pages 11–12](stitch.pdf#page=11) construct the table without a coloring oracle. It contains a basis of the zero section and matches all triple frequencies conditional on that section. Its pair frequencies match the entire closure.
- [Pages 13–14](stitch.pdf#page=13) recover the source count from an exact probability. With suitable sizes, $P$ approaches $1/2$ on uncolorable sources and $1/4$ on colorable ones. Comparing an approximation with $3/8$ decides the source problem in this family.
- [Pages 15–16](stitch.pdf#page=15) account for the cost of writing the reduction and prove the converse using approximate counting under P = NP.

### Running the predictor

In this directory, the following example uses three disjoint edges with one terminal per component. The routine assumes the promises on page 2. It returns an estimate and a certified absolute error bound. Asking for zero error may trigger exponential enumeration.

~~~python
from fractions import Fraction
from itertools import product
from check_stitch import predict

rows = [f for f in product(range(3), repeat=6)
        if all(f[i] != f[i+3] for i in range(3)) and sum(f[:3]) % 3 == 0]
print(predict(rows, 0, 1, 2))                       # 289/864, radius 1/32
print(predict(rows, 0, 1, 2, gain=Fraction(1, 8)))  # 1/3, radius 0
~~~

Run the checks with Python 3.10 or later and assertions enabled. Rebuild the follow-up with TeX Live and Latin Modern.

~~~sh
python3 -B check_stitch.py > stitch-actual.txt
diff -u stitch-expected.txt stitch-actual.txt
pdflatex -no-shell-escape -halt-on-error stitch.tex
pdflatex -no-shell-escape -halt-on-error stitch.tex
pdflatex -no-shell-escape -halt-on-error stitch.tex
~~~

The checks include all 1,096 labeled simple graphs on three through five vertices, a promised 72-row example, the finite switch calculations and two projections onto terminals, guards and outputs. They do not instantiate the entire reduction. The proofs await independent review. P versus NP remains open.

## Original paper

**Can three separate readings reveal that two vertices always agree when any two complete draws are independent?**

A device samples proper 3-colorings of an undisclosed graph. The reader chooses one vertex per draw. With fully independent redraws every answer is a fresh uniform color, even under adaptive queries.

## Keep one ternary sum

Choose a fresh uniform vertex $A$ for each block of three draws. Keep it hidden. Draw the three colorings independently and condition on

$$
X^1_A+X^2_A+X^3_A=0 \pmod 3 .
$$

One can implement this by translating every color of the final draw by a common offset. Only the chosen vertex and the running ternary sum need to pass between draws. Every two full colorings have the original product law, even given $A$.

For a list of queried vertices $i,j,k$, let $T_3(i,j,k)$ be one if the answer sum is zero and $-1/2$ otherwise, **averaged over the experiment**. If $G_{ij}=1-\tfrac32\Pr[X_i\ne X_j]$ for a single coloring, [Lemma 1, p. 2](reset.pdf#page=2) gives

$$
T_3(i,j,k)=\frac1n\sum_a G_{ia}G_{ja}G_{ka}.
$$

In the graph with every edge except $CD$ on four vertices, the chance of a zero sum is $5/8$ for both $C,C,C$ and $D,C,C$. Replacing the first address by a neighbor gives $3/16$. An independent reset gives $1/3$ for all three lists.

## What the probabilities determine

- [Theorem 2, p. 3](reset.pdf#page=3) compares the profiles $T_3(C,k,k)$ and $T_3(D,k,k)$ over all $k$. They coincide exactly when every proper coloring has $C=D$. It gives an explicit lower bound on the profile gap.
- [Theorem 4, pp. 5–6](reset.pdf#page=5) recovers **all pair frequencies** in the sense of uniqueness. Among positive semidefinite matrices giving the cubic array, $G$ is the unique one of minimum trace. The proof allows repeated columns and singular matrices. It uses $f^2=\overline f$ for each ternary phase character. We give no efficient general minimization algorithm for the cubic constraint.
- [Theorem 3, p. 4](reset.pdf#page=4) gives an explicit reconstruction for the four-draw protocol by two positive semidefinite square roots and a linear system.
- [Theorem 7, p. 10](reset.pdf#page=10) compares rules using only coincidences among row indices. With pairwise independent uniform indices, their largest absolute coefficient for a centered triple is $1/(M-2)$ on $M\ge3$ rows.

## How many independent blocks?

[Theorem 5, pp. 7–9](reset.pdf#page=7) constructs two isomorphic labeled graphs on $18m$ vertices of maximum degree at most 16. The specified pair disagrees with probability zero or $p=1/(1+2^{m-1})$. The reader knows both candidates and interacts with the device for one unknown candidate. The signs specify the equation at the hidden vertex.

| Draws in one block | Signs | Independent subsets of draws | Optimal blocks on this family for error at most $1/3$ |
| --- | --- | --- | --- |
| 2 | $+,-$ | Single draws | $\Theta(p^{-4})$ |
| 3 | $+,+,+$ | All pairs | $\Theta(p^{-6})$ |
| 4 | $+,+,-,-$ | All triples | $\Theta(p^{-4})$ |

The rare colorings come from one factor of a graph product. In the cubic array, every mixed term contains a single factor with mean zero. Four draws allow a term with two factors of each kind. This accounts for the change in sample cost. The lower bounds allow adaptive choices within and across blocks.

## Can the population be certified before sampling?

[Theorem 8, pp. 13–16](reset.pdf#page=13) extends the four-position existence and uniqueness result in [When local counts determine a population](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/243a32ef7690039d1908307d324dce8bbdeccc5e/papers/collective-counts/counts.pdf) from seven rows to **nine**. It starts with consistent integer counts on at most four positions. For a pin $A$ specifying letters at some positions, let $n(A)$ be its count. The required matrix has entries $K[A,B]=n(A\cup B)$ for pins of size at most two, using zero for conflicts.

If $K$ is positive semidefinite and the total is at most nine, a unique population realizes the tables. The conclusion even allows signed input entries and guarantees uniqueness among nonnegative measures. The rank need no longer equal the number of distinct rows. On the full three-bit cube it is seven for eight distinct rows.

The proof removes determined rows, reduces mass nine to a balanced eight-row problem and glues local tables by their sign products. A separate calculation gives an exact threshold of 24 for the first possible **negative table entry** under the matrix and integer conditions. The maximum total guaranteeing a population remains open.

The checker compares all 312 consistent families on five reduced columns at each of masses eight and nine. At either mass the 60 passing the matrix test agree exactly with a separate enumeration using cube characters.

## When more draws stop helping

[Lemma 9, p. 17](reset.pdf#page=17) gives the limit of one common anchor. Each draw contributes just the observed color and the color at the hidden vertex. Even with many adaptive blocks, two populations with the same pair tables yield identical observations. This applies to the distinct ranks in [The rank of the pairwise closure](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/d8fb8a81cefa33dc4fe39db5ec309fa697e3b496/papers/pair-closure-rank/closure.pdf). The populations are a table and its closure. If both populations were promised to be all proper colorings of graphs on the same labels, equal pair supports would already force equal populations.

[Theorem 10, pp. 18–19](reset.pdf#page=18) changes the hidden reads. For a block of $r$ words, independently choose one uniform hidden address $A_j$ per earlier word and consult all those addresses in the last word. Use signs $b_j$ summing to zero modulo three and condition on

$$
\sum_{j<r} b_j(X^j_{A_j}-X^r_{A_j})=0 \pmod 3 .
$$

Every $r-1$ complete draws are independent. For a population invariant under global color permutations, the exact readout laws for all such experiments through length $k$ recover every marginal through order $k$. The maximum number of hidden reads per word is $k-1$, in addition to the one visible read. No smaller budget works in general. The lower bound permits adaptive tests and arbitrary positive-probability conditioning events based on the permitted observations.

On three positions compare all 27 words with the nine satisfying $x_1+x_2+x_3=0$. Every common-anchor experiment agrees. With two separate hidden addresses and visible reads at positions 1, 2 and 3, the chance of a zero sum becomes $1/3$ versus $11/27$. [Corollary 11](reset.pdf#page=19) gives the sharp sample cost on the corresponding family of one-equation examples. Computing the readouts from a graph remains a separate problem.

## Reproduction and limits

In this directory with Python 3.10 or later and assertions enabled, run

~~~sh
python3 -B check_reset.py > actual.txt
diff -u expected.txt actual.txt
~~~

The standard-library checker uses integers and rational arithmetic. It enumerates the joint experiments for the four-vertex example. It checks all 1,099 labeled simple graphs on one to five vertices, including 593 colorable graphs with singular $G$. It enumerates both graphs of Theorem 5 through $m=5$. For the separate-address rule the script counts answers by convolution and inverts the resulting arrays on their ranges. It verifies 570 character means, including the singular four-vertex example. The finite checks cover examples and algebraic steps.

Rebuild the PDF with TeX Live and Latin Modern.

~~~sh
pdflatex -no-shell-escape -halt-on-error reset.tex
pdflatex -no-shell-escape -halt-on-error reset.tex
pdflatex -no-shell-escape -halt-on-error reset.tex
~~~

The observation model assumes access to properly sampled colorings and the specified joint reset. With a fixed known anchor $C$, the sum of answers to $C,C,D$ gives the within-coloring difference directly. The sample lower bounds concern a hidden uniform anchor and a hidden graph. Supplying the actual edge list distinguishes these two graphs immediately.

The proof awaits independent review. There is no Lean formalization or priority claim. P versus NP remains open.

Nicolas Breuillaud coordinates Kernel R and sets its research priorities. ChatGPT (OpenAI) developed the proofs, checker and manuscript from the proposed question.
