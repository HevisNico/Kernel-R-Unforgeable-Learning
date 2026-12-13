# Kernel R · Does the order of rejections reveal the retained bits?

**13 December 2026 · A conditional independence theorem, a counterexample and a public change of coordinates**

## Result

The answer depends on the source of the two command tapes. For two independent tapes in which every sequence has positive probability there is a precise answer, valid even for long memory. Before conditioning on a private weight, the retained string and the entire rejection string are independent for every mask **if and only if** the two log laws have identical pair interactions and neither has an interaction of order three or higher. Their one-site biases may be different at every time.

For the actual pairing at a fixed weight the criterion can be weaker. A four-symbol source with one step of memory can also defeat the current pairing. In one example the public and private bits are each marginally fair and the first public orientation predicts the first retained bit with probability $81/82$ on a specified conditioning event.

A proposed change to public processing recovers a uniform, independent 6,543-bit string for **any homogeneous first-order Markov law on the four command pairs**, conditional on sufficient capacity and successful truncation. The selector needs no transition probabilities. It uses independent links or, more generally, the joint symmetry in Section 4. The complete rejection record remains visible. This result concerns the selected public randomness. It does not erase information already carried by other parts of the record.

| Source law | Entire rejection word given the mask | Public string before the period check |
|---|---|---|
| Independent and identically distributed (IID) four-symbol blocks | Independent of the retained word | Uniform with the original pairing |
| Independent binary Markov tapes with matching transition odds ratios | Independent of the retained word | Original pairing can be biased |
| Arbitrary homogeneous first-order four-symbol Markov law | May depend on the retained word | Uniform and independent with the proposed selector, given its frame |
| Fixed time-dependent first-order transitions | May depend on the retained word | Proposed rank independent given the frame, possibly biased |
| Unrestricted memory, feedback or unmodelled observations | No general guarantee | No general guarantee |

In the asymmetric example of Sections 5 and 6, the lower tape copies the preceding bit with probability $1/64$ and otherwise refreshes. The upper tape always refreshes. With the new selector the probability of failing the source checks is below $2^{-141}$. The 256-bit output meets the conditional $2^{-144}$ distance target of PR 64 under its other assumptions. These are bounds for a test law chosen for this note. They do not measure a device.

## 1. What the repositories specify

This continues the [rejected-trials experiment](../rejected-trials/README.md). The reference is [PR 64](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/64) at [a4198387](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/a4198387bfcf094cb7441fe1bc5b456259d34bc5/learning-manufacture/key-between-two-lessons/rejected-trials). Its [seed lemma](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/a4198387bfcf094cb7441fe1bc5b456259d34bc5/learning-manufacture/key-between-two-lessons/rejected-trials/README.md#2-public-coins-from-rejections) proves a swap symmetry for IID blocks. That proof allows dependence between the two choices in a block. The [process experiment](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/a4198387bfcf094cb7441fe1bc5b456259d34bc5/learning-manufacture/key-between-two-lessons/rejected-trials/processes.py) draws command tapes before reading the responses. Rounding the state of a cell between contacts cannot establish a probability law for those tapes.

Three distinctions matter in [Kernel R at 0872fded](https://github.com/HevisNico/kernel-R/tree/0872fded225d4495560c4e847ccb59c2fa7e1929).

- [CELL.md](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/model/CELL.md) leaves source schedules and wiring to the protocol.
- [T4](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/noise-decided-key/RESULTS_T4.md) rejects a constant landing hazard in the simulated runs. It measures the timing of a landing. It does not supply the joint law of both command tapes.
- [The race-order experiment](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/noise-decided-key/order/RESULTS_ORDER.md) distinguishes a tie from a late loser after a freeze. Its recorded order is a different observable from the succession of rejected first sums here.

Use $a,b$ for the choices **before** the upper endpoint complements its command. The first pair of commands is $(a,1-b)$. The next three slots are fixed by the first pair.

| Choices | Letter | First sum | Contribution |
|---|---|---|---|
| 00 | $A_0$ | 1 | Private 0 |
| 11 | $A_1$ | 1 | Private 1 |
| 01 | $R_0$ | 0 | Public rejection 0 |
| 10 | $R_2$ | 2 | Public rejection 2 |

Let $M$ mark accepted positions, $X$ list the retained values and $J$ list the ordered rejection labels. The original code pairs consecutive entries of $J$ within each link, skips equal pairs and drops a final odd label. An unequal pair gives 0 for $(0,2)$ and 1 for $(2,0)$. The first 6,543 bits across the 15 links give $S=(u,D)$ with 144 challenge bits and 6,399 Toeplitz bits.

We distinguish $J\perp X\mid M$ from the **seed requirement** on a particular statistic. The latter includes uniformity but concerns only the selected bits,

$$
\Pr(S=s\mid X=x,C=c)=2^{-6543}.
$$

Here $C$ is the rest of the information used in the proof, with the selected orientations removed, before checking the public string for short periods. It may include extra variables given to the observer for the proof. In particular we condition on all unused private choices and the reference weights. The observer eventually sees the ordered rejection record. Conditioning on that complete record would fix $S$.

## 2. An exact criterion for the original order

### Theorem 1 · Independent tapes with arbitrary time dependence

Fix a tape length $L$ and a public setup. Suppose the two complete binary tapes are independent with positive probability on every string. Initially take all accepted positions in $X$. Write $s_i=2a_i-1$, $t_i=2b_i-1$ and $m_i=s_it_i$. Then $m_i=+1$ on an acceptance and $-1$ on a rejection. Given the mask, $t_i=m_i s_i$.

Expand the two log probabilities in products of spins. For $\chi_I(s)=\prod_{i\in I}s_i$ write

$$
F(s)=\sum_I f_I\chi_I(s),\qquad G(t)=\sum_I g_I\chi_I(t).
$$

The products form an orthogonal basis by summing over independent signs. The conditional log mass, up to an additive constant, is

$$
F(s)+G(ms)=\sum_I (f_I+g_I\chi_I(m))\chi_I(s).
$$

For a fixed mask, independence is equivalent to additive separation of this function into an accepted part and a rejected part. By uniqueness of the expansion every coefficient touching both parts must vanish.

- If $|I|=2$, every split gives $\chi_I(m)=-1$. Thus $f_I=g_I$.
- If $|I|\ge3$, splitting off either one or two rejections gives both signs. Hence $f_I=g_I=0$.
- Constants and individual biases never cross a split.

Conversely, those conditions eliminate all crossed terms. This proves necessity and sufficiency simultaneously for every mask. For a common pair coefficient $J_{ij}$ the cancellation is visible directly,

$$
J_{ij}(s_i s_j+t_i t_j)=J_{ij}(1+m_i m_j)s_i s_j.
$$

This also covers pair interactions at long distances. Conditioning further on separate functions of $X$ and $J$ preserves the independence on each resulting class. A common latent variable that is later averaged out can invalidate the result.

**Markov specialization.** For a positive two-state transition matrix $P$ the spin interaction of a step is one quarter of

$$
\log\frac{P_{00}P_{11}}{P_{01}P_{10}}.
$$

This follows by taking the alternating sum of the four log entries. Independent Markov tapes therefore separate exactly when these odds ratios agree at each transition. Initial biases are free. Equality of marginal frequencies alone says nothing about the ratio.

For a positive four-letter Markov chain directly, the analogous condition is that both $2\times2$ cross blocks $P_{A,R}$ and $P_{R,A}$ have rank one. Indeed each crossed factor must split into a row factor and a column factor. Necessity follows by fixing all other positions and varying the two letters on one crossed edge. Only that edge survives in the cross-product ratio.

### Theorem 2 · The actual pairs at fixed weight

Assume pair interactions but allow unequal ones. Put $\Delta_{ij}=f_{\{i,j\}}-g_{\{i,j\}}$. Keep the first $n$ accepted signs at a fixed nontrivial weight. Give away any other accepted values, the mask, unordered rejection pairs, unpaired labels and unused orientations. Let $(p_j,q_j)$ be the two times in the $j$th selected unequal pair and let $d_j=s_{p_j}=-s_{q_j}$. The only mixed term left is

$$
\sum_{i\in X}\sum_j s_i d_j B_{ij},\qquad
B_{ij}=\Delta_{i p_j}-\Delta_{i q_j},
$$

where $i\in X$ denotes a retained time. The selected orientations are independent of the private arrangement **if and only if each column of $B$ is constant over those times**.

Sufficiency follows because $\sum s_i=2w-n$ is fixed. For necessity, swap a plus and a minus at two private times and reverse just one public pair. The rectangular difference of log masses is $\pm4(B_{ij}-B_{i'j})$. Independence forces it to be zero. At the PR sizes the private period screen leaves such swaps for every pair of private times. There are $\binom{6398}{w-1}$ choices for the rest and fewer than $2^{66}$ choices can spoil either arrangement. The test concerns the law before the public period screen.

There can still be pure orientation fields and interactions. Uniformity also requires those remaining nonconstant terms in the orientation log mass to vanish. For example, take two independent stationary fair Markov tapes, both staying with probability $9/10$. For the mask of three rejections, fix an unequal first pair and the last symbol $R_0$. The orders $R_0R_2R_0$ and $R_2R_0R_0$ have relative weights $1:81$. Matching interactions guarantee independence, yet the original coin is biased.

**A short test for exact fairness at every length.** In a positive homogeneous four-state chain with initial law $\pi$, the original disjoint-pair symmetry for every length and every fixed accepted string holds exactly when the two rejection rows are identical and the ratio of the two incoming rejection columns is the same in every row and equals $\pi_{R_0}/\pi_{R_2}$. To see necessity, write $U=R_0,V=R_2$. Comparing $UV$ and $VU$ gives $\pi_U P_{UV}=\pi_V P_{VU}$. Appending any one fixed letter forces $P_{Uz}=P_{Vz}$ for every $z$. Prepending either acceptance forces the remaining incoming ratios. Conversely each rejection contributes a common odds factor for its label, so exchanging two unequal labels preserves the whole path mass. This all-length test is stronger than a test at a single acquisition length.

## 3. A counterexample that survives the screens

Take two **independent** stationary fair binary Markov chains. Tape $a$ stays with probability $9/10$, tape $b$ with probability $1/10$. Condition on two rejections forming an unequal pair followed by two acceptances of weight one. Write $d$ for the public orientation and $x$ for the first retained bit. The conditional joint law is

| | $x=0$ | $x=1$ |
|---|---:|---:|
| $d=0$ | $1/164$ | $81/164$ |
| $d=1$ | $81/164$ | $1/164$ |

Inside each pair both tapes flip. At the boundary, either the first tape stays and the second flips, or the reverse happens. These factors are $81/100$ and $1/100$. Everything else cancels. Both marginals are fair, the rule $x=1-d$ succeeds with probability $81/82$, and the distance from the product of the marginals is $20/41$.

**At the actual size**, let the first link start with an unequal rejection pair followed by 20,478 acceptances. Reveal the unused accepted values. Fix private weight 3,200 and apply the period check. Within an acceptance run every step has the same factor $9/100$, regardless of whether the retained bit changed. The accepted words with either first bit are equinumerous by complementation, which also preserves the period check. Thus the same table holds. A second link can supply 6,542 further orientations, all zero except the last, and then 7,396 acceptances. The other links may be all acceptances. For either first bit the final one prevents every public period from 1 to 64. One may condition on the indicated suffix to test the first orientation.

This is a positive-probability witness to failure of conditional independence. Its particular mask is rare. The fraction $81/82$ is neither an average over masks nor a prediction rate for an implemented device. The example reveals one raw bit in a statistical sense. It makes no claim of recovering the final key.

## 4. Recovering a public seed with one step of memory

### Theorem 3 · Keep public neighbours fixed

The selector uses the same acquisition, the same private positions and the two public masks already broadcast. Use the original **block times** starting at zero. Never first compress the record by discarding the acceptances.

1. Select an odd internal time $i$ only if $i-1,i,i+1$ are all rejections. An even neighbour may serve two centres. No two selected centres are adjacent.
2. On each link, group centres by the ordered values of their two neighbours. There are four groups per link. The frame records the full mask, every rejection outside the centres and the number $r_g$ of labels 2 in each group of size $n_g$. Membership depends on the frame alone.
3. For each group list the zero-based locations $i_1<\cdots<i_{r_g}$ of its labels 2 within the group. The integer $\sum_{j=1}^{r_g}\binom{i_j}{j}$ ranges bijectively from zero to $\binom{n_g}{r_g}-1$. This follows by partitioning subsets according to their largest element.
4. Combine those integers in mixed radix, first link and first context least significant, in the order $00,02,20,22$. Write $V$ for the integer and $T=\prod_g\binom{n_g}{r_g}$ for the size of its range.
5. Put $k=6543$. Stop if $T<2^{k+160}$ or $V\ge 2^k\lfloor T/2^k\rfloor$. Use $S=V\bmod 2^k$, with the low 144 bits for $u$, then apply the original public period check. The quotient $\lfloor V/2^k\rfloor$ may be revealed. The 160-bit margin is a design choice controlling the incomplete interval. It is not needed for uniformity.

**Proof.** Fix the entire accepted string as well as the frame. For a first-order Markov chain the only path factors touched by a centre with neighbours $l,r$ and letter $z$ are

$$
P_{l z}P_{z r}.
$$

Distinct centres touch disjoint transitions. Initial and final letters stay fixed. For a homogeneous transition matrix these two factors depend only on the group and on the centre label. Permuting centres within a group preserves their product. Every assignment in the frame has equal mass on every positive-probability fibre, including with zero transition entries. The same holds for the product over independent links. In fact the proof needs only invariance of the joint law under these permutations, including any extra conditioning.

Consequently $V$ is uniform on $[0,T)$ independently of the accepted string given the frame. Every complete interval contains every $k$-bit word once. Conditional on retaining a complete interval, even given its quotient, the output is uniform and independent of the private word. Incomplete-interval loss is below $2^{-160}$ at the capacity threshold. The **frame, quotient and selected bits reconstruct the full public record**. The private entropy calculation must already give away the frame. Full reconstruction is checked by the inverse in the accompanying code.

An acceptance-only filter preserves this conclusion. A filter depending only on $S$ preserves independence but changes the uniform law to the uniform law on its passing set. In particular we use the challenge and Toeplitz split before that filter in the proof. We do not assume two independent pieces after screening.

### How far the argument extends

For **fixed time-varying** first-order kernels the centre product may depend on the position. It is still a function of public letters alone, so given the frame the joint mass factors into a private term and a rank term. Independence survives. Fairness follows if, for each group with positive factors, the local odds

$$
\frac{P^{(i)}_{l,R_2}P^{(i+1)}_{R_2,r}}
     {P^{(i)}_{l,R_0}P^{(i+1)}_{R_0,r}}
$$

are the same at every centre in that group. A known phase can be included in the group. A hidden drifting regime correlated with both strings cannot in general be averaged away. A mixture of homogeneous laws that each have uniform ranks on the same frames does preserve uniformity.

For a homogeneous source with known memory at most $h$, fix centres at a spacing of $h+1$ or more, away from the endpoints. Require all $h$ neighbours on both sides to be rejections and group by the two ordered neighbourhoods. Every transition window of length $h+1$ touches at most one centre. Its affected factors are again determined by the group and the centre. This proves the same statement with a potentially smaller capacity. The 6,703-bit capacity calculation below is for $h=1$ only. The negative control in the tests gives a two-step process for which the one-step selector leaks.

The argument applies to the **command process**, conditional on the specified setup. If acquisition errors, missing trials or later aborts select an orientation using a private sign, a second proof is needed. Fixing an observation before a public challenge is announced is insufficient if that observation is already correlated with the future challenge.

## 5. Private entropy and the existing extraction proof

We give two concrete laws, each with independent links and independent endpoints, started at stationarity. On each transition an endpoint copies its last choice with probability $\theta$ and otherwise refreshes from its original Bernoulli marginal. The lower and upper means are $1/4$ and $3/4$. The copy decisions and refresh draws are independent. Their internal flags are not disclosed. The measured channel must account for any implementation leakage.

| Case | Copy probabilities $(\theta_a,\theta_b)$ | Public processing |
|---|---|---|
| Asymmetric | $(1/64,0)$ | Theorem 3 |
| Matched | $(1/128,1/128)$ | Original PR pairing |

The first case violates the matched odds condition. The second keeps the current code and permits nonuniform orientations. Neither source law is inferred from experimental traces.

### A second-moment bound for swaps

Let $U$ be uniform on $r$-subsets of $n$ positions. Tilt it by a positive mass $L$ whose ratio under any one swap is at most $R\ge1$ in either direction. Put

$$
K(R)=\frac{(R+1)^2}{4R}.
$$

Expose a uniform random ordering of the selected positions. At every step the conditional means of $L$ for any two possible next choices differ by a factor at most $R$. Exchanging those two positions bijects their completions, leaving the final subset equal or one swap away. For any positive random variable $Y$ in $[a,b]$,

$$
\frac{\mathbb E Y^2}{(\mathbb E Y)^2}
\le \frac{(a+b)^2}{4ab}
$$

by averaging $(Y-a)(Y-b)\le0$ and maximizing over the mean. Apply this bound conditionally to each successive conditional mean of $L$ and iterate. For the tilted law $p$ this gives

$$
\sum_x p_x^2\le K(R)^r/\binom nr.
$$

Exposing uniform binary coordinates and coupling the suffixes identically proves the analogous bound $\mathbb E_U(p/U)^2\le K(R)^k$ for a $k$-bit law with single-flip ratio at most $R$.

### Obtaining the ratios

Fix all other public data used in the respective proofs, including unused private values. Let $r=\min(w,6400-w)$. In the IID reference law any two private arrangements of that weight have equal mass.

**Asymmetric.** Relative to an IID lower tape, each of its transition factors is one of $193/192,63/64,67/64$ for a repeated zero, a flip or a repeated one. Swapping a private one and zero affects at most four factors. Thus $R_X=(67/63)^4$. One can fix any representative public order in the frame since the centre permutations leave the mass of each private arrangement unchanged. The public ratio is $R_S=1$ before its period screen.

**Matched.** Put $v=1-\theta$, $g_0=1+\theta/3$, $g_2=1+3\theta$ and $\lambda=g_0g_2/v^2$. Both endpoint odds ratios equal $\lambda$. The relative factors for accepted letters at consecutive block times are $g_0g_2$ if equal and $v^2$ if different. At a mixed boundary with rejection $j$ the relative factor is $g_j v$, independent of the accepted sign. Hence $R_X=\lambda^4$.

For a pair of successive rejections $i,j$ **at adjacent block times**, the relative factor is $g_i g_j\lambda^{-\mathbf 1[i\ne j]}$. Each rejection contributes its $g$ once per incident transition. On reversing a selected unequal pair, the two full degree-two factors cancel. Only the two exterior sides can cost a factor each. A side next to another rejection costs at most $\lambda$, a side next to an acceptance costs one, and a missing side at a tape endpoint costs at most $g_2/g_0\le\lambda$. Between the two selected rejections there are either only acceptances or a single unchanged unequal edge. Thus $R_S=\lambda^2$ even conditional on all other orientations. Theorem 1 supplies independence of the words, including under the separate coarse conditioning.

### Accounting for the public seed in the joint view

Let $B=K(R_S)^k$, $H$ be the 352 bits of residue and fingerprint, and $p$ be the private law after its checks on a given link. The weight is already known. The collision estimate used by PR 64 yields the following **squared** one-link bound, where $d_s$ is the total variation distance for seed $s$ including $H$ and the scalar observations,

$$
\mathbb E_{s\sim U_k}d_s^2\le
\frac14\,2^{4864+352+674}\sum_x p_x^2.
$$

Indeed, for each fixed challenge, apply Cauchy–Schwarz over the $2^{4864}$ outputs, at most $2^{352}$ helpers and the probability measure with reference density $q$. For weights $a_x=p_x f_x(z)\mathbf 1[H(x)=h]$ the squared deviations from the mean, summed over outputs and averaged over uniform Toeplitz seeds, are at most $\sum a_x^2$ by the two-universal collision inequality. Then sum over helpers and integrate. The stated scalar Gaussian model gives $\int f_x^2/q<2^{674}$. Finally average over the challenge. This derivation keeps the square until after averaging.

Independence allows the same $p$ to be used for all seeds in the fibre. Cauchy–Schwarz over uniform seeds therefore gives

$$
\mathbb E_{s\sim p_S} d_s\le
\sqrt{B\,\mathbb E_{s\sim U_k}d_s^2}.
$$

This step would generally be false with a seed selected as a function of $X$. The public period failure probability is at most $\sqrt{2^{65-k}B}<2^{-3230}$ in both examples. Before the private period screen the effective bound in the square root uses

$$
B\sum_x p_{\rm pre}(x)^2
 \le B\,K(R_X)^r/\binom{6400}{r}.
$$

The reciprocal on the right is log-concave in $r$. Its minimum on $2638\le r\le3200$ occurs at an endpoint. Exact integer comparisons give the following bounds in bits. Displayed decimals are for orientation.

| Case | $r=2638$ | $r=3200$ | Certified lower bound before the private period screen |
|---|---:|---:|---:|
| Asymmetric, guarded | 6192.696 | 6323.552 | 6192 |
| Matched, original | 6207.891 | 6345.438 | 6207 |

Fewer than $2^{65}$ private words are removed. Their probability is at most $\sqrt{2^{65}\sum p_{\rm pre}^2}$, so squared renormalization costs less than a factor of two. Both cases clear 6,186 effective bits after the private screen.

Use the same 15-link product comparison, private spanning tree and final public-marginal replacement as in [PR 64, Section 4](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/a4198387bfcf094cb7441fe1bc5b456259d34bc5/learning-manufacture/key-between-two-lessons/rejected-trials/README.md#4-privacy-amplification-and-the-six-readers). If $h_*$ is the last column less one, the final key distance is bounded by

$$
\frac{15}{1-2^{-3230}}\sqrt{2^{4864+352+674-h_*}}<2^{-144}.
$$

This uses the original measurement and disclosure assumptions, including simulation by independent scalar Gaussian channels with $L/\sigma\le0.27$, correct public sums, independent private links after conditioning, at most 16 named byte positions per block after extraction on private links, a connected private graph, honest operation and discrepancies within the correction budget. No such bound is asserted for arbitrary physical observations, selective failures, compromised hosts or active changes of the acquisition transcript.

For a separate wrong-correction estimate, assume the wrong candidates are independent of the unscreened challenge under the coarse conditioning. A conditional flip ratio $R_S$ bounds the probability of any next bit given a prefix by $R_S/(1+R_S)$ by summing paired suffixes. The 15 polynomials have at most 660 bad challenge values in total. The resulting bound is

$$
\frac{660}{1-2^{-3230}}
\left(\frac{R_S}{1+R_S}\right)^{144}.
$$

It is below $2^{-134}$ in the guarded case and below $2^{-126}$ in the matched case. The latter is a weaker confirmation guarantee than the IID one. The independent-seed argument by itself provides no private entropy. A source could emit the same accepted sign every time.

## 6. Availability with unequal memories

Here we prove an abort probability below $2^{-141}$ **for the asymmetric law only**, with 20,480 blocks on each of 15 independent links. This is a source calculation. It excludes communication and device failures.

For indicators whose conditional success probabilities given the past are at least $p$, the chance of at most $j<mp$ successes in $m$ trials is bounded by

$$
\left(\frac{mp}{j}\right)^j
\left(\frac{m(1-p)}{m-j}\right)^{m-j}.
$$

To see this, iterate the conditional moment bound $\mathbb E[t^I\mid\text{past}]\le1-p+pt$ for $0<t<1$ and choose $t=j(1-p)/(p(m-j))$. The program checks the powers by integer comparison.

**Matches.** Each new trial has match probability at least $191/512$ given the full past. The bound at $j=6400$ costs less than $2^{-237}$ per link.

**Centres.** Split the odd internal times into their two classes modulo four. Within either class the three-site windows are disjoint. There are at least 76,785 windows in each class across links. For each window the chance of three rejections is at least $((63/64)(5/8))^3$, by requiring a refresh at every step. Thus the chance of fewer than 32,000 centres in total is at most $2\cdot2^{-190}$. The two classes need not be independent.

**Capacity.** Fix the mask and everything outside the centres, before revealing group counts. The centre labels are independent conditional on this information. For $f_{00}=193/192$, $f_{11}=67/64$, $f_{01}=f_{10}=63/64$, their odds for label 2 versus 0 between neighbours with lower choices $u,v$ are

$$
f_{u1}f_{1v}/(9f_{u0}f_{0v}).
$$

All four probabilities of label 2 lie between $3/32$ and $1/8$. The chance of fewer than 2,000 labels 2 among at least 32,000 centres is below $2^{-290}$. For any specific centre string with at least 2,000 such labels the probability is at most $(29/32)^{32000}7^{-2000}$. There are at most $2^{14\cdot60}$ possible count vectors for the 60 groups. Each vector with insufficient capacity contains fewer than $2^{6703}$ strings. Multiplication bounds the remaining shortage probability by $2^{-200}$. This count does not assume that group frequencies are typical on each link.

**Weight and private periods.** Extend one link indefinitely for this bound. This avoids conditioning its first 6,400 accepted signs on meeting a deadline. At each step the lower transition matrix $P$ has second column $(63/256,67/256)^\top$. With $H=\operatorname{diag}(1/4,3/4)$ the next accepted sign has transition matrix

$$
U=PH+P(I-H)U
 =\frac1{127}\begin{pmatrix}64&63\\63&64\end{pmatrix}.
$$

The equation conditions on the first step, allowing rejections to continue. The positive match probability ensures eventual acceptance. Flipping the whole chain exchanges the two tails and preserves its transitions. The two-sided weight failure is therefore the same for either starting sign. Initialize the calculation with a fair sign. For the probability of weight $j$ ending in each sign, iterate

$$
a'_{j}=(64a_j+63b_j)/127,\qquad
b'_j=(63a_{j-1}+64b_{j-1})/127.
$$

Retain only $j\le2637$, start with $a_0=b_1=1/2$ and round **up** on a $2^{-224}$ grid. Weights never decrease. Twice the resulting bound on the lower tail, times 15 links, is less than $(4/5)2^{-141}$. The private period cost is at most $15\cdot2^{65}(64/127)^{6399}<2^{-200}$.

Adding the above costs, the incomplete interval loss $2^{-160}$ and the public period cost $2^{65-6543}$ proves the claimed total. The [PR's IID availability argument](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/a4198387bfcf094cb7441fe1bc5b456259d34bc5/learning-manufacture/key-between-two-lessons/rejected-trials/README.md#2-public-coins-from-rejections) is not used in this calculation.

## 7. Checks and reproduction

From the repository root, run the following on Linux with Python 3.10 or later and assertions enabled. The Python code uses only the standard library.

```sh
cd learning-manufacture/key-between-two-lessons/rejection-order
sh repeat.sh ../../..
```

Omit the checkout argument to check only the parts that run in isolation. Both modes verify [file digests](SHA256SUMS.txt) and compare the results with the committed transcripts.

- [checks.py](checks.py) compares the log-law characterization with 6,561 pairs of three-spin laws and the fixed-weight criterion with 4,096 interaction matrices. It checks 19,488 local likelihood ratios. In the asymmetric example with the actual marginal biases, the original four-block table has cross-product ratio $11907/12931$, so even that mild memory spoils exact separation.
- It also enumerates all $4^9=262{,}144$ nine-letter paths and $3^9=19{,}683$ public records. Among 522 nontrivial frames with private variation, a fixed change of transition matrix leaves the rank independent in every case and makes it biased in 310. A separate negative control makes the next letter depend on the letter two steps back.
- [budget.py](budget.py) verifies the integer inequalities, the next-acceptance chain and the upward-rounded finite weight calculation. Floating-point logarithms only label the results.
- [guards.py](guards.py) implements the forward and inverse public encoding. `replay.py` uses public deterministic fixtures for sizes and round trips. No key material or digest is printed.

### Integration with the six readers

The [replay](replay.py) checks the digests of the reference modules from [a4198387](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/a4198387bfcf094cb7441fe1bc5b456259d34bc5/learning-manufacture/key-between-two-lessons) before running them. Use a trusted checkout. To run just these two integration tests from this directory, pass the parent directory directly to Python.

```sh
python3 -B replay.py ..
python3 -B replay.py .. --fresh
```

| Public fixture | Matches per link | Guarded centres | $\lfloor\log_2 T\rfloor$ |
|---|---:|---:|---:|
| Original IID | 7,623–7,862 | 37,338 | 17,244 |
| Asymmetric | 7,549–7,822 | 37,529 | 17,088 |
| Matched | 7,505–7,750 | 37,915 | 16,928 |

The threshold is 6,703 and exactly 6,543 bits are used. Capacity is a count of public arrangements, never a count of secret bits. These deterministic fixtures reproduce the wiring, correction at the boundary, Toeplitz reduction and agreement, without serving as evidence for a physical source law.

The optional fresh Linux test substitutes the asymmetric draw and guarded selector in memory in the coordinator and spawned processes. Six readers and 15 link processes exercised 307,200 four-slot blocks. All 15 corrections succeeded, all 60 directed tags were verified and the six masked results agreed. The coordinator received neither a key nor a key digest. This is a trusted-host simulation. It adds no independent seed draw. The reference acquisition still consumes randomness to choose the input tapes.

See the [finite checks](checks.txt), [parameter bounds](budget.txt), [standalone counts](standalone.txt), [integration checks](replay.txt) and [fresh process run](fresh.txt). The code is variable-time research software.

## 8. What would settle the physical question?

First specify which device or external generator supplies $a,b$ and what an observer can condition on. The source of PR 64 and the simulated race in Kernel R play different roles. For the original pairing, estimate the cross-product odds of transitions on each endpoint and look for unequal interactions, higher-order terms and common disturbances. For the guarded version, compare centres with the same two public neighbours across time, temperature and previous private signs. Vary signs two or more steps away as a negative control. Keep misses, restarts and every failed run, and reserve devices and sessions absent from calibration.

Those checks can refute the model. A finite clean run cannot establish exact path symmetries for unobserved histories. A physical claim would require a source mechanism or a quantitative error bound for the joint law, along with a separate observation model and read-error argument. For background on the limits of statistical validation see [NIST SP 800-22 Rev. 1a](https://csrc.nist.gov/pubs/sp/800/22/r1/upd1/final). The algebra and finite bounds above are derived in this note.
