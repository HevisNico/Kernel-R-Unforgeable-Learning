# A disjoint partition for adaptive reads

**Author** — Nicolas Breuillaud

We use the block and private-coordinate method of [Beame, Saks, Sun and Vee (BSSV)](https://homes.cs.washington.edu/~beame/papers/randomts.pdf), especially Sections 4 and 5. The change is to choose a single scale for almost all inputs. The dominant read count may still depend on the input. It will cost a factor of at most 4k in a counting step, with no overlap factor in the error. All bounds below are for sufficiently large n.

## 1. Parameters and goal

Use a deterministic layered program on n input symbols with at most $2^S$ states per layer, $1\le S=o(n)$. Its next coordinate can depend on the entire current state. Fix a constant $0<\eta<1/10$ and put

$$
u=\log(n/S),\qquad k=\left\lfloor c_\eta\sqrt{u/\log u}\right\rfloor.
$$

Here logs have any fixed base greater than one and $c_\eta>0$ is sufficiently small. In particular k tends to infinity. Assume the program makes at most $(k-2)n$ queries, padding shorter paths. Append a full scan ignoring the answers and retaining the output. For bit or trit outputs we can use at most $2^{S+2}$ states throughout.

A **cell** consists of a fixed assignment outside two disjoint coordinate sets A and B, and arbitrary independent choices from a list on A and a list on B. In this argument A denotes a set, distinct from the scalar information parameter in the overview. Call these lists the legs. A leg's density is its size divided by the number of all words on its coordinates.

We will cover all but $\eta$ of the uniform input mass by **disjoint, constant-output cells**, where $m=\min(|A|,|B|)$ satisfies

$$
m\ge n^{1/2},\qquad \log(n/m)=O_\eta(k^2\log k),
\qquad \max(|A|,|B|)\le4m.
$$

Each leg on b coordinates has density at least $2^{-b/k^8}$. All statements concern the original uniform input measure.

## 2. One scale for most inputs

Define

$$
J=\lceil 100k/\eta\rceil,\qquad H=k^{40},\qquad
q_j=H^{-3j}\ (1\le j\le J),\qquad q_*=q_J,\qquad
r=\lceil q_*^{-6k}\rceil .
$$

Since $\log r=O_\eta(k^2\log k)$, take $c_\eta$ small enough that $r\le(n/S)^{1/4}$. Divide the schedule into r consecutive blocks of length at most $3kn/r$. Equal lengths up to rounding suffice. The slack permits the different boundaries used in the [information bound](information.md). On a fixed input x let $D_i$ be the set of blocks reading coordinate i, counting a block just once. These sets are nonempty because of the scan. Write $n_a$ for the number with $|D_i|=a$. Then $\sum a n_a\le kn$, so at least half the coordinates have multiplicity at most 2k.

For each j look at the largest of $n_a q_j^a$ for $1\le a\le4k$, breaking ties towards the smaller a. The maximizing index is nonincreasing with j. Except at the endpoints and indices next to a change, at most $8k+2$ exceptions in total, the same index $\ell$ maximizes at $j-1,j,j+1$. For any such j write $q=q_j$ and $W=n_\ell q^\ell$. Then

$$
W\ge n q^{2k}/(4k),\qquad
n_a q^a\le W H^{-|a-\ell|}\quad(a\ne\ell). \tag{1}
$$

For $a\le4k$ compare to the maximizing term one scale to the left when $a>\ell$, or one to the right when $a<\ell$. For $a>4k$, divide by the lower bound on W to get $4k q^{a-2k}\le H^{-a}$. The exceptions thus cost less than $\eta/4$ in probability for uniform j, **for every fixed x**.

## 3. Colour the blocks once

Independently colour each block red with probability q, blue with probability q, and grey otherwise. A is the set of coordinates read exclusively in red blocks, B those read exclusively in blue blocks. Given a good scale for x, the number of red-private coordinates of multiplicity $\ell$ has expectation W. Changing one block colour changes this count by at most $3kn/r$. Exposing the independent colours sequentially, the successive differences of the conditional expectations have this same bound and are pairwise orthogonal. Hence the variance is at most $9k^2n^2/r$. The chance of a deviation exceeding $W/4$ is at most

$$
\frac{144k^2n^2}{rW^2}\le\frac{2304k^4}{r q_*^{4k}}=o(1).
$$

The same holds for blue. Define a predictor of A using the **red and grey traces alone**. Predict membership if no grey block reads the coordinate and exactly $\ell$ red blocks read it. Its symmetric difference from A consists of two sets.

* Red-private coordinates of multiplicity other than $\ell$.
* Coordinates read in exactly $\ell$ red blocks, at least one blue block and no grey blocks.

By (1) the expected size of this difference is at most

$$
W\left(\frac{2}{H-1}
+\sum_{s\ge1}\binom{\ell+s}{s}H^{-s}\right)
=W\left(\frac{2}{H-1}+(1-H^{-1})^{-\ell-1}-1\right)
=O(kW/H).
$$

Indeed a coordinate of multiplicity $\ell+s$ has probability $\binom{\ell+s}{s} q^{\ell+s}$ of contributing to the second set. Markov's inequality bounds the probability of more than $W/k^{14}$ errors by $O(k^{15}/H)=o(1)$. Swap the colours for B.

Consequently, for each x, except with probability less than $\eta/2$ over the joint scale and colouring, both private sets have sizes in $[W/2,2W]$ and both predictions have at most $W/k^{14}$ errors. Average over x. **Fix one scale and one colouring** for which this holds on at least $1-\eta/2$ of the inputs. Call these inputs good. The integer $\ell$ and W may still vary with x. For all of them the smaller coordinate set has size at least

$$
m_* = n q_*^{2k}/(8k)\ge n/(8k r^{1/3}).
$$

In particular $m_*\ge\sqrt n$, $\log(n/m_*)=O_\eta(k^2\log k)$ and $r(S+2)=o(m_*/k^8)$. For the last estimate use $r^{4/3}S/n\le(S/n)^{2/3}$, which tends to zero faster than any inverse power of k.

## 4. Cells and density

Record the states at the ends of the r blocks, including the final output. There are at most $2^{r(S+2)}$ transcripts. For a fixed transcript each block can be run as a separate adaptive query tree starting in its specified entry state. Only actual inputs realizing the transcript are assigned to it.

Group inputs by transcript, A, B and their values outside $A\cup B$. Every group is a cell. To splice the A part of x with the B part of y from that group, each red block follows its path on x, each blue block follows its path on y, and the grey paths agree. Each block reaches its prescribed exit state. The new private sets are exactly A and B. Indeed, on the fixed outside coordinates a coordinate not read in grey must have been read in both colours on both inputs. Thus it remains outside. The groups partition all inputs and the output is fixed in each.

It remains to show that cells of low density contain little **good** mass. Fix a transcript and run only its red and grey trees. The resulting queried coordinates and their values form a partial assignment called a stem. All completions follow the same red and grey paths, even those that fail other transcript checks. Distinct stems of this transcript therefore give disjoint full cylinders. For a stem coming from an actual input its unqueried set is exactly B. Put $b=|B|$.

For this fixed stem the predictor of A is determined once $\ell$ is specified. Any good input with this stem has $W\le2b$. Hence the number of cells meeting the good inputs of this stem is at most

$$
4k\sum_{j\le 2b/k^{14}}\binom n j \le 2^{b/(2k^8)}. \tag{2}
$$

Indeed A determines the outside assignment from the stem. The logarithm of the sum is $O((b/k^{14})\log(e n k^{14}/b))=O_\eta(b\log k/k^{12})$ by the binomial tail bound. Here $b\ge m_*$ and the factor 4k is absorbed. The predictor need not be constant on the cell. The counting is **per stem**, where the red and grey traces are fixed.

Within one stem cylinder, the fraction contributed by a particular cell is at most its B-leg density, since all coordinates outside B are fixed. By (2), cells with B-leg density below $2^{-b/k^8}$ contain at most a $2^{-m_*/(2k^8)}$ fraction of that cylinder in good inputs. Sum first over the disjoint stem cylinders of a transcript, then over all transcripts. The resulting fraction of the full input space is at most

$$
2^{r(S+2)-m_*/(2k^8)}=o(1).
$$

The same argument applies to the A leg. Keep the **entire** cells meeting good inputs that pass both density bounds. This loses at most $\eta/2+o(1)$ in all and proves the partition claim. There is no conditioning of the leg distributions on being good.

## 5. What can be predicted on a cell?

Let $f(x)=x^\top Mx$ over a prime field of size p equal to two or three. On a cell with legs U and V the only term involving both legs is $u^\top P v$, where $P=(M+M^\top)_{A,B}$. All other terms depend on at most one leg. For a nontrivial character $\chi$ the matrix with entries $\chi(u^\top P v)$ on the full spaces has spectral norm $p^{(|A|+|B|-\operatorname{rank}P)/2}$. Indeed its row Gram matrix has entries $p^{|B|}$ for two rows differing by an element of the left kernel and zero otherwise. The single-leg phases do not change this norm. For leg densities $\alpha,\beta$, Cauchy–Schwarz gives

$$
\left|\mathbb E_{U\times V}\chi(f(x))\right|
\le p^{-\operatorname{rank}P/2}/\sqrt{\alpha\beta}.
$$

If the rank is at least $m/k^6$, this is at most $2^{-m/(2k^6)+5m/(2k^8)}=o(1)$ uniformly on retained cells. It suffices to check a disjoint m by m submatrix. The [linear-size ternary construction](quadratic.md) gives rank at least $m/2$ there.

Character inversion now puts every value at probability $1/p+o(1)$ in every retained cell. The program output is constant on each of them. Disjointness gives ternary avoidance success at most $2/3+\eta+o(1)$ on uniform inputs. The argument applies separately to every fixing of the random coins with uniform bounds on the loss, so it also applies to randomized programs. Taking $\eta<\epsilon/2$ proves the [read lower bound](README.md). Over the binary field the corresponding prediction limit is $1/2+\eta+o(1)$.

## AI disclosure and verification

### [Kernel R project statement](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/main/RESEARCH.md#credits)

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

### Contributions to the M2 study

ChatGPT (OpenAI) developed the mathematical constructions and proof arguments, drafted the research notes, and implemented and ran the Python checks. The M2 arguments in these notes have not been formalized in Lean. The computational checks cover finite instances and do not establish the asymptotic results.
