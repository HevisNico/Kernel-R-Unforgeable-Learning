# What survives a reset with a hidden anchor?

**Kernel R** · Research preprint for review · 16 December 2026

[Paper (PDF, 16 pages)](reset.pdf) · [LaTeX source](reset.tex) · [Finite checks](check_reset.py) · [Expected output](expected.txt) · [Prior work](prior-work.md) · [Search log](searches.csv)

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

## Reproduction and limits

In this directory with Python 3.10 or later and assertions enabled, run

~~~sh
python3 -B check_reset.py > actual.txt
diff -u expected.txt actual.txt
~~~

The standard-library checker uses integers and rational arithmetic. It enumerates the joint experiments for the four-vertex example. It checks all 1,099 labeled simple graphs on one to five vertices, including 593 colorable graphs with singular $G$. It enumerates both graphs of Theorem 5 through $m=5$. See [p. 11](reset.pdf#page=11) for the limits of the checks.

Rebuild the PDF with TeX Live and Latin Modern.

~~~sh
pdflatex -no-shell-escape -halt-on-error reset.tex
pdflatex -no-shell-escape -halt-on-error reset.tex
pdflatex -no-shell-escape -halt-on-error reset.tex
~~~

The observation model assumes access to properly sampled colorings and the specified joint reset. With a fixed known anchor $C$, the sum of answers to $C,C,D$ gives the within-coloring difference directly. The sample lower bounds concern a hidden uniform anchor and a hidden graph. Supplying the actual edge list distinguishes these two graphs immediately.

The proof awaits independent review. There is no Lean formalization or priority claim. P versus NP remains open.

Nicolas Breuillaud coordinates Kernel R and sets its research priorities. ChatGPT (OpenAI) developed the proofs, checker and manuscript from the proposed question.
