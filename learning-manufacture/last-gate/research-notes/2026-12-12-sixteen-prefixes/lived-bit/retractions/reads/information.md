# Replacing the memory cap by retained information

**Author** — Nicolas Breuillaud

Use the [same hard distribution](README.md) and a randomized adaptive algorithm with no width restriction. X is the uniform input and R the independent randomness fixing a deterministic layered program. For the entire persistent state $Z_t$ we have

$$
I(X;Z_t\mid R)=H(Z_t\mid R),
$$

because fixing X and R determines the state. Entropies here are in bits. The index-to-trit output translation costs no queries and cannot increase the terminal entropy. Reading a constant slot can be simulated by a dummy query. A local simulation keeps the original state at every layer, so the information bound transfers.

Write $A=1+T^{-1}\sum_{t=1}^T H(Z_t\mid R)$ and suppose $A=o(n)$. Use the [partition parameters](partition.md) with A in place of S. Assume $T\le(k-2)n$. Append the scan and pad to kn steps while keeping just the decoded trit after the original program ends. The sum of conditional entropies is at most $kn(A+2)$.

## Choose a few inexpensive boundaries

Partition the kn time indices into r consecutive windows of lengths differing by at most one. For each of the first $r-1$ windows choose the time with smallest $H(Z_t\mid R)$ in that window. Use those times as internal boundaries and kn as the final one. Each block has length at most $2\lceil kn/r\rceil\le3kn/r$. These are deterministic times chosen from the distribution before observing the run.

Let Q be the joint transcript of boundary states, including the final trit. Conditional subadditivity and the minimum-versus-average bound give

$$
H(Q\mid R)\le 2+\frac{kn(A+2)}{\lfloor kn/r\rfloor}\le 4r(A+2).
$$

This selection of low-cost cuts is related to the cumulative-memory argument of [Beame and Kornerup, Section 7](https://eccc.weizmann.ac.il/report/2023/005/download/). The next step uses actual conditional probabilities.

## Discard rare transcripts

Let $D=8r(A+2)/\eta$. The nonnegative variable $-\log_2\Pr[Q=q\mid R=\rho]$ evaluated at the sampled pair $(q,\rho)$ has mean $H(Q\mid R)$. Markov's inequality discards at most $\eta/2$ of the joint mass if we ignore transcripts of conditional probability below $2^{-D}$. For **each** fixing of R at most $2^D$ transcripts remain.

Now run the partition argument for each fixed tape. The single scale and colouring can depend on that tape. The bound on the mass of bad inputs holds before discarding transcripts. Keep whole cells of retained transcripts. In the counting step $D$ replaces $r(S+2)$ and still satisfies $D=o(m_*/k^8)$ for fixed $\eta$. Therefore, after averaging over tapes, the total lost mass is at most $\eta+o(1)$. We never restrict a cell according to the particular points where the algorithm errs. Character mixing bounds avoidance on all retained cells by $2/3+o(1)$. Taking $\eta<\epsilon/2$ proves the claim.

The argument bounds a sum of information over time, averaged over runs. It is compatible with easy individual inputs and with high memory on rare executions. There is no assumption that the algorithm stores literal input coordinates.

## AI disclosure and verification

### [Kernel R project statement](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/main/RESEARCH.md#credits)

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

### Contributions to the M2 study

ChatGPT (OpenAI) developed the mathematical constructions and proof arguments, drafted the research notes, and implemented and ran the Python checks. The M2 arguments in these notes have not been formalized in Lean. The computational checks cover finite instances and do not establish the asymptotic results.
