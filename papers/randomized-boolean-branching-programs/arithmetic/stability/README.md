# Local stability of queried sets

**Nicolas Breuillaud** · Results and calculations · 14 December 2026

[Arithmetic bounds](../README.md) · [Finite checks](check_stability.py) · [Recorded output](results.txt)

## Results under review

Use the [randomized bit-probe model](../programs.md) with $1\le S=o(n)$ bits of working memory. Time counts every traversed layer, including idle steps. The layer index costs no storage. Let $X$ be uniform in $\mathbb F_{2^n}$ in any fixed binary basis. The target is $F(X)=(-1)^{\mathrm{Tr}(\lambda X^{-1})}$ for any fixed $\lambda\ne0$, with $0^{-1}=0$. Write $J$ for the output sign and $u=\log_2(n/S)$.

- **With local stability**, predicting this bit with fixed positive advantage requires $\Omega(nu^2)$ steps. The order of queries can depend on the input. The condition below also permits exceptional paths.
- **For arbitrary adaptive programs** running within $n\lfloor u/40\rfloor^2$ steps, fixed advantage requires substantial uncertainty about the set of addresses read in a random block, even given the random tape, every boundary state, the output and the block index. The quantitative bound is below. An unrestricted squared-logarithmic time lower bound remains open.

## Block parameters and local test

For sufficiently large $u$, pad to $nq^2$ steps and cut into $R$ consecutive blocks as equal in length as possible. Use

$$
q=\lfloor u/40\rfloor,\quad R=2^{6q},\quad a=S2^q,\quad
H=S2^{12q},\quad h=\lfloor n2^{-10q-8}\rfloor.
$$

Fix the tape, the proposed sequence of boundary states, the output and the block index. For a consistent path $P$ between the prescribed endpoints, let $A(P)$ be its set of queried coordinates. The number $c(P,P')$ of conflicting replies on the intersection of two sets is the minimum Hamming distance between completions of the two paths.

Mark any paths exceptional. Give every remaining path an $a$-bit label. Both choices are functions of the fixed context and local path alone, independent of the auxiliary colours below. For any two nonexceptional paths with the same label require

$$
c(P,P')\le H\quad\Longrightarrow\quad
\max\{|A(P')\setminus A(P)|,|A(P)\setminus A(P')|\}\le h.
$$

Let $W$ be the sum of the lengths of exceptional blocks on the actual run. The proposed estimate for every admissible marking is

$$
|\mathbb E JF(X)|\le \Pr[W>nq/16]
 +(q+2)\exp\left(-\frac{2^{2q}}{8q^4}\right)
 +2^{R(S+a+3)-qS2^{8q}}.
$$

Both explicit error terms tend to zero. A marking with $\Pr[W>nq/16]=o(1)$ suffices for the conditional time bound. One sufficient case uses a single label and no exceptions. If changing one bit from a fixed entry introduces at most $L$ new addresses uniformly over all inputs, a shortest sequence of bit changes gives the local test whenever $LH\le h$.

## Calculation by stages

1. **Missed positions.** Give each block two independent random colours, one from a pair and one from $q$ choices. Use the first on exceptional paths and the second on ordinary paths. On a fixed run with $W\le nq/16$, the expected numbers missed per group are at least $n2^{-q/16}$ and $n(1-1/q)^{q^2}\ge n2^{-2q}$ respectively, by convexity. A colour change costs at most $2nq^2/R$ positions. Bounded differences at half the lower bounds gives the exponential term above.
2. **Records.** Record the exits, flags, labels and output in at most $R(S+a+3)$ bits. A group simulates its blocks from their proposed entry states and checks the exits, flags, labels and missed-position threshold. Induction over the blocks recovers exactly the proposed execution when all groups accept. Apply the estimates to the original uniform measure before summing over records.
3. **Common unread positions.** Take $b_0=S2^{8q}$, $b_i=16^i b_0$ for $1\le i\le q$, and $d_i=4+2(i-1)$. Before group $i$, the $2^{d_i}$ translated inputs have diameter at most $8b_0+4\sum_{j=1}^{i-1}b_j<b_i\le H$. Relative to one reference copy, all other copies together can add at most $2^{2q+2}Rh\le n2^{-2q-6}$ positions. Starting from $\lfloor n2^{-2q-1}\rfloor$ missed positions leaves at least $m=\lfloor n2^{-2q-2}\rfloor$ in common.

For a real function $G$, let $\Delta_v G(x)=G(x)G(x+v)$ and iterate for tuples. Each new direction is the XOR of two independent uniform masks of weight $b_i$. Its maximum point mass is $1/M_i$ for $M_i=\binom n{b_i}$. Write $D_j$ for the ordinary group indicators. Let $A_i$ be the supremum of $|\mathbb E_x\Delta_{\boldsymbol v}(F\prod_{j=i}^qD_j)(x)|$ over independent prefixes $\boldsymbol v$ of $d_i$ directions of the prescribed sizes. Here independence of a prefix means linear independence over $\mathbb F_2$.

Write $\pi_i=\binom m{b_i}/M_i$ for ordinary groups. The [four-translation estimate](../../main.pdf#page=4) applied to their joint accepting leaves gives

$$
A_i^4\le \pi_i^{-4}\left(2^{d_i+2}/M_i+A_{i+1}\right).
$$

A direction that enters the previous span ends that term immediately. Only an independent extension pays the later normalization. For $D=2^{4+2q}$ the [inverse estimate](../characters.md#2-every-nonzero-linear-output-bit-of-field-inversion) gives $A_{q+1}\le(2D-1)2^{-n/2}+D2^{-n}\le2^{-n/3}$. Now $\log_2 M_i\ge28qb_i$ and $\pi_i\ge2^{-(2q+4)b_i}$ yield $A_i\le2^{-2qb_i}$ by backward induction.

For the two exceptional groups use the [simultaneous estimate](../translations.md) with $m_0=\lfloor n2^{-q/16-1}\rfloor$ and $\pi_0=\binom{m_0}{b_0}/M_0$. The sixteenth power of the contribution of one record is at most

$$
\pi_0^{-64}(15/M_0+A_1)\le
2^{(4q+192)b_0}\left(15\cdot2^{-32qb_0}+2^{-32qb_0}\right)
\le 2^{-16qb_0}.
$$

Summing the resulting $2^{-qb_0}$ over the records gives the last error term.

**Other targets.** Multiplication by $(-1)^P$ for any Boolean polynomial $P$ of degree at most $4+2q$ preserves the bound because its last difference is constant. The [Legendre interval calculation](../characters.md#3-quadratic-residuosity-in-ordinary-binary-notation) also applies. The union of the direction supports has size at most $8b_0+4\sum_{j=1}^q b_j<5H=o(n)$ and $\log_2 D=o(n)$, giving a terminal mean of modulus at most $2^{-n/2+o(n)}$. The degree-five power map from the arithmetic supplement has constant high differences, so the same terminal estimate fails there.

## Entropy and limits

For a uniform block index independent of the run, let $B$ be the queried set and $Z$ the fixed context above. Label the $2^a$ most probable sets in each context and mark the others exceptional. Each unlisted set has conditional probability at most $2^{-a}$. For success $1/2+\varepsilon$,

$$
H_{\rm Sh}(B\mid Z)\ge a\Pr[B\text{ unlisted}]
\ge\frac{a}{32q}\Pr[W>nq/16]
\ge\frac{a}{32q}(2\varepsilon-o(1)).
$$

The middle inequality uses the maximum block length. This is a marginal entropy bound. The same lower bound on the miss probability, $(2\varepsilon-o(1))/(32q)$, holds for any list of up to $2^a$ predicted sets allowing $\lfloor h/2\rfloor$ symmetric differences. Use the first matching label and apply the triangle inequality.

**Counterexample to automatic stability.** Set $S=64q$, $n=S2^{40q}$. Each block of length $B_0=nq^2/R$ contains $w=4a$ fresh $q$-bit selectors. Each selector chooses among $2^q$ disjoint payload lists of length $B_0/w-q>h$. Use disjoint payload positions within a block and reuse them across blocks, keeping all selectors separate. The running parity needs only $q+1$ bits including the current selector. Holding the other input bits fixed, two distinct selector strings change at most $qw\le H$ bits. The entire boundary record has at most two values. At most one string per record and label can be nonexceptional, giving probability at most $2^{a+1-qw}$ per block. This program computes a different function.

**Collision limit.** For $s$ groups treated simultaneously, the mean of the $2s$-direction product of any sign is at least $1/\binom n{b_\ell}$ for each slot $\ell$. A zero direction makes the product one. Conditional on any fixed direction, averaging over another direction and the base point gives a mean of squares. This limits the simultaneous estimate even when mask sizes differ.

For some fixed schedules of $T=\lceil16nu\rceil$ queries, the simultaneous bound cannot fall below $2^{-rS}$ for **any** partition into $r$ consecutive blocks and grouping of these blocks. The threshold is the cost of summing a uniform estimate over $2^{rS}$ possible boundary records.

- For $s$ groups set $v=\log_2(n/(rS))$. Beating that threshold would require $v>2s$ and $\sum_j\log_2(n/m_j)<2v/4^s$, where $m_j$ counts positions missed by group $j$. Indeed for the smallest mask size $b$, the collision bound requires $\log_2\binom nb>4^s rS$, so $b>rS/(2(v+2))$ and $\log_2(en/b)\le4v$. Each of the two containment probabilities for group $j$ is at most $(m_j/n)^b$.
- Thus some union of at most $r$ intervals with at least $T/s$ slots must miss $m'=\lceil n2^{-2v/4^s}\rceil$ positions. For independent uniform addresses the union bound for each $(r,s)$ is at most $\binom{T+2r}{2r}\binom n{m'}\exp(-m'T/(ns))$. Its logarithm is at most $O(r(\ln u+\ln S+v))-8m'u/s$. Since $m'/r\ge S2^{v/2}$, $s<v/2$ and $m'\ge\sqrt n$, the sum over all eligible pairs tends to zero.

This is a limitation of that numerical estimate. It does not bound the actual correlation or the number of records attained.

## Reproduction

Run in this directory with Python 3.10 or later, with assertions enabled.

~~~sh
python3 -B check_stability.py > observed.txt
diff -u results.txt observed.txt
~~~

The checks include 196,608 record comparisons, 5,376 translated cubes with matching tags, eight conditional entropy contexts, 144 sampled field cubes and 18 integer parameter budgets. The small examples test individual identities. The budget checks use the large scales above.

## AI disclosure and verification

[Kernel R project statement](../../../../RESEARCH.md#credits)

Nicolas Breuillaud coordinates the Kernel R research programme and sets its research priorities. Claude (Anthropic) and ChatGPT (OpenAI) perform most of the technical and mathematical work, including model development, proof construction, implementation and manuscript preparation. Lean checks formal proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

**Contributions to these calculations.** ChatGPT (OpenAI) developed the mathematical arguments, prepared the documentation, reviewed related work and implemented and ran the finite checks. The asymptotic results have not been independently verified or formalized in Lean. The finite checks do not certify them.
