# What changes relative to the earlier bounds?

**Author** — Nicolas Breuillaud

This targeted comparison with primary sources makes no claim of priority. The argument for the ternary recording is self-contained. The final cross-check below additionally uses a published binary rank bound.

## Previous work

* [Ajtai, A Non-linear Time Lower Bound for Boolean Branching Programs](https://theoryofcomputing.org/articles/v001a008/), Theory of Computing 1 (2005). Quadratic forms with high-rank submatrices already gave a deterministic obstruction to simultaneous linear time and sublinear space. The published article follows earlier versions of this work.
* [Beame, Saks, Sun and Vee (BSSV), Time-Space Trade-Off Lower Bounds for Randomized Computation of Decision Problems](https://homes.cs.washington.edu/~beame/papers/randomts.pdf), JACM 50 (2003), Sections 4–6. Our block decomposition, exclusive coordinates, fixed query traces outside one leg, multiplicity estimates and character bound have direct antecedents here. Theorem 5.3 gives a cover with multiplicity at most $2k-1$. Their Corollary 5.4(ii) pays for this in the error. Theorem 6.6 treats small error and Corollary 6.7 uses repetition for constant error.
* [Rao and Sinha, A Direct-Sum Theorem for Read-Once Branching Programs](https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2016.44), 2016, Definition 2.3. They study average information retained about the prefix in a read-once model. Here the program chooses addresses and may reread them. The information is about the full input, conditional on the independent random tape.
* [Beame and Kornerup, Cumulative Memory Lower Bounds for Randomized and Quantum Computation](https://eccc.weizmann.ac.il/report/2023/005/), Section 7. Their low-width boundary selection for single-output functions motivates our choice of cuts. The [information argument](information.md) instead charges conditional entropy at each cut and discards a controlled mass of rare transcripts.
* [Spielman, Linear-Time Encodable and Decodable Error-Correcting Codes](https://www.cs.yale.edu/homes/spielman/PAPERS/linearTimeIT.pdf), 1996, gives good codes with linear-size encoding circuits. [Brehm, Ishai and Resch, Fast Bounded-Independence Functions and Their Duals](https://doi.org/10.4230/LIPIcs.ITC.2026.8), ITC 2026, Theorem 24 and Remark 25, obtain exact uniformity on a fixed number of independent inputs with fast linear maps. Our use of codes seeks small bias on every matrix character and then tests a growing-dimensional kernel. The random row addresses are fixed as circuit wiring. We make no O(n)-random-bit sampling claim.

## Changes in this argument

1. **One partition for almost all the mass.** BSSV already have disjoint rectangles for a fixed pair of subforests. The issue is combining choices. Here the probability scales are ordered and the maximizing multiplicity is monotone. Most scales work for each input. Averaging fixes one scale and colouring, while allowing different inputs to have different dominant multiplicities. Only the per-stem list of predicted coordinates pays for this variation. The retained cells stay disjoint. No amplification is needed.
2. **Size of the recording.** Inserting an arbitrary dense matrix as a circuit with a gate per entry would give a bound in the wrong parameter. Sampling pairs of a linear-size code's outputs and testing the kernel supplies high submatrix ranks with a linear gate count.
3. **Relation rather than evaluation.** A legal answer can avoid either of two labels and can name any auxiliary. The one-coordinate port rotations and the fixed label map convert even this freedom into avoidance of a quadratic value. The lower bound needs no promise on how ties are broken.

## A separate test against the published Boolean bound

Write $u=\log(n/S)$ for $1\le S=o(n)$. On page 184, BSSV Corollary 6.7 gives a constant-error lower bound of order $n\sqrt{u}/(\log u)^{3/2}$ for their explicit Boolean function. The [partition here](partition.md) yields order $n\sqrt{u/\log u}$ for that same worst-case bounded-error task. This removes a factor of $\log u$ relative to that specific corollary. Here is the full implication.

The Boolean input consists of $x\in\mathbb F_2^n$ and $2n-1$ bits y defining a Hankel matrix H by its anti-diagonals. The answer is $x^\top L(H)x$ with L the strictly lower triangular part. Fix one y satisfying [BSSV Corollary 6.5, page 183](https://homes.cs.washington.edu/~beame/papers/randomts.pdf#page=30). Such a y exists. Their bound for square submatrices of side m above $(1024+64\log_2 n)^2$ is at least

$$
\frac{m}{2(1024+64\log_2(n/m))^2}-2.
$$

Queries to y can be answered by constants. For disjoint coordinate sets the cross block of $L(H)+L(H)^\top$ agrees with H, since only the diagonal was lost. All retained cells have $m\ge\sqrt n$ and $\log(n/m)=O_\eta(k^2\log k)$. The displayed lower bound exceeds $m/k^6$ for large k, because $k^4(\log k)^2=o(k^6)$ and $m/k^6$ tends to infinity. The binary character estimate now bounds average prediction over uniform x by $1/2+\eta+o(1)$ for every fixing of the random coins. A worst-case constant advantage would hold on every input for this y, giving a contradiction for sufficiently small fixed $\eta$. The original branching-program size cap $2^S$ also bounds layer widths after unrolling with a clock.

This comparison is specific to the indicated statements and parameters. It does not certify bibliographic novelty. The time bound is mildly superlinear in the number of input symbols under a memory restriction. It gives no superpolynomial lower bound and no separation between P and NP.

## AI disclosure and verification

### [Kernel R project statement](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/main/RESEARCH.md#credits)

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

### Contributions to the M2 study

ChatGPT (OpenAI) developed the mathematical constructions and proof arguments, drafted the research notes, and implemented and ran the Python checks. The M2 arguments in these notes have not been formalized in Lean. The computational checks cover finite instances and do not establish the asymptotic results.
