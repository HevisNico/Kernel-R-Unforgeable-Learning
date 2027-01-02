# Ratio feedback can make a discarded report an attracting state

The [earlier recovery experiment](../recovery/paper.pdf) used a reference fit and a single intervention. Here the same internally computed update runs at every step. The experiment adds this law to the model. The law was chosen during exploration. An unmodified Transformer has no such update.

## One changing matrix

Use the [language experiment](../paper.pdf) with four transfer prefixes and twelve queries. Let $J$ and $X$ contain their respective frozen hidden rows. The checkpoint supplies $W_0$. With rowwise softmax define

$$
\bar W=W_0-\operatorname{softmax}(JW_0^\top)^\top J/128,\quad
A=X\bar W^\top,\quad K=XJ^\top/128.
$$

Write $A_4,K_4$ for the first four rows. For a four-row table $P$ of distributions over the 512 tokens, set

$$
U(P)=P^\top J/128,\qquad
T(P)=\operatorname{softmax}(2(A_4+K_4P)).
$$

Only $U$ is specific to the run. The ordinary output matrix is $\bar W+U$. In exact arithmetic $P=K_4^{-1}JU^\top$ by the [inverse bound](../recovery/order.md). The representation stores the update separately from its public baseline. In numerical experiments the script solves this linear system at every step. Inverting a rounded sum can behave very differently.

Each step computes $Q=T(P)$, the distribution the ordinary model would pass on. Put $\rho_{iv}=P_{iv}/Q_{iv}$, then normalize within each row and store $U(P^+)$, where

$$
P^+_{iv}=\frac{P_{iv}^2\exp(\rho_{iv})}
                   {\sum_u P_{iu}^2\exp(\rho_{iu})}.
$$

Squaring favours mass already concentrated on a token. The other factor favours a token whose contribution to the current layer would shrink severely if the model learned again from its own predictions. Only the four fixed transfer prefixes participate in this comparison. The rule sees no token labels, counts, candidate list, clock or earlier weights. It commutes with any common relabelling of the vocabulary and model parameters. Its coefficients are design choices.

## A uniform claim

Use at least three extra votes for the installed name $z$, with the additional initial vote independently set to either name. Let $B$ be the incoming sharpened distribution before the last correction. Any number of the earlier protocol's permitted corrected fits may precede it. Use one final common report $F$, any of the 512 indices. Define

$$
Y=0.8B+0.2e_F,\qquad P=T(Y).
$$

The last corrected teacher is discarded. A silent fit stores only $U(P)$. Every later step applies the same autonomous update.

**Claim.** Assume the affine bounds of the earlier experiment and the additional baseline span bound below. Every row of $P^+$ places more than $0.999$ on $F$. This remains true under all subsequent steps in exact arithmetic. Each row converges to $e_F$. At the ordinary output gain this makes either of the two names win all twelve queries when it was the last report. A separate fixed gain suffices to make any reported token win all twelve.

**Calibration.** The script [ratio.py](ratio.py) checks the following rational and outward exponential inequalities using [the original affine rows](../features.txt) and their uncertainty of one millionth per scalar. All $K_{ij}$ are positive. Write $s_i=\sum_j K_{ij}$, which exceeds $9.5$ on all twelve rows. On the first four,

$$
10<s_i<10.27,\qquad \sum_jK_{ij}(1-B_{jz})<0.37,\qquad
P_{iz}>0.999,\qquad Q_{iz}>0.999 .
$$

Indeed the source lower bounds use three extra votes with the initial vote opposed, the least favourable case. Each source target gap then increases with the extra vote count. After any previous corrections the incoming mass exceeds $0.999$ by the earlier invariant. In the case $F=z$ we also have $1-P_{iz}<t=1.05\cdot10^{-7}$.

For the vocabulary-wide statement we assume $\max_v A_{iv}-\min_v A_{iv}<30$ on each transfer row. This is a separate numerical checkpoint check. It implies $T(D)_{iv}>\exp(-90)$ for **every** row-stochastic $D$, since its logit span is at most $2(30+10.27)$ before normalization over 512 tokens.

## Why the first step selects the report

Fix a transfer row and omit its index where possible. Dividing two softmax odds cancels the baseline,

$$
\rho_v=\frac{P_z}{Q_z}
\exp\left(2\sum_j K_{ij}\left[Y_{jv}-Y_{jz}-P_{jv}+P_{jz}\right]\right).
$$

**Disagreement.** If $F\ne z$, the bracket for $v=F$ is at least $0.2-0.8+0.998=0.398$. For any other rival it is at most $0.2+1.6(1-B_{jz})$. Hence

$$
\rho_F>0.999\exp(20\cdot0.398)>2800,\qquad
\rho_v<\exp(2(0.2\cdot10.27+1.6\cdot0.37))/0.999<200\quad(v\ne F).
$$

The latter also covers $v=z$ directly. Since $P_F>\exp(-90)$, the total mass outside $F$ after updating is at most $511\exp(180+200-2800)$. Even after division by the smallest new prediction, bounded below by $\exp(-90)$, every other ratio is below one.

**Agreement.** If $F=z$, each rival bracket is at most $1.6(1-B_{jz})$. Thus $\rho_v<\exp(3.2\cdot0.37)/0.999<4$ on rivals. Their total updated mass is at most $\exp(4)t^2/0.999^2<10^{-12}$. Both the old and new states now have more than $0.999$ on $F$ in every row. Each coordinate moves by less than $0.001$, so each logit moves by at most $2\cdot10.27\cdot0.001$. The log normalizer moves by at most the same amount. Writing $Q^+=T(P^+)$ gives $Q_v/Q_v^+<\exp(0.05)$. Consequently

$$
\rho_v^+=\frac{P_v^+}{Q_v^+}
\le \frac{\rho_v P_v \exp(\rho_v)}{P_F^2}\frac{Q_v}{Q_v^+}
<\frac{4t\exp(4.05)}{0.999^2}<1\qquad (v\ne F).
$$

## Why repeated changes preserve the result

Both cases have entered the same region, $P_F>0.999$ with $\rho_v<1$ for every $v\ne F$ in each row. Within it,

$$
1-P_F^+\le\frac{\exp(1)}{0.999^2}(1-P_F)^2 <0.001.
$$

The same bound on the change of log probabilities now gives $\rho_v^+<0.001\exp(1.05)/0.999^2<1$ for each rival. This proves invariance and convergence. The inequalities defining the region are proof devices. The update never checks them and needs no stopping time.

## A limit on expressing the recovered state

For a fixed common nonnegative gain $g$, score the twelve queries by $A+gKP$. This is precisely the output layer $\bar W+gU$. Choose $g$ once, before the first observation. The feedback calculation always uses $Q=T(P)$, regardless of the observation gain. At $g=1$ the original margin check exceeds seven logits on the twelve queries whenever either name has more than $0.999$ on every row. Starting from the silent state the winner is $z$. After updating it is $F$ whenever $F$ is either name.

For the entire vocabulary let

$$
\Gamma=\max_i\frac{\max_v A_{iv}-\min_v A_{iv}}{s_i}.
$$

If $g\le\Gamma$, no choice of row-stochastic state can make **every possible report** a strict winner on every query in its own run. On a maximizing row take the token minimizing the baseline. Its advantage from the added term over the token maximizing the baseline cannot exceed $g s_i$. This proves necessity within the common-gain family. Conversely $g>\Gamma/0.998$ suffices whenever each row assigns more than $0.999$ to the intended token. The checkpoint gives $2.92<\Gamma<2.93$. Thus three is the first positive integer gain sufficient for all reports in this family. This bound concerns expressing the result through these particular scores. Other readers are unconstrained by it.

## Controls and precision

With ordinary self-distillation $P^+=Q$ the initial region $P_z>0.999$ maps into itself. The same holds for any convex mixture of $P$ and $Q$, even if the mixing weight depends on the state. Neither output gain ever dislodges $z$ under these controls. If only winners survive transmission then $P=e_z$ everywhere, and ratio feedback itself preserves this state exactly. These two failures have different causes. In the first case the dynamics keep the choice fixed. In the second the surviving states coincide across reports.

The [checkpoint record](ratio.txt) counts token indices and query positions. The binary64 code solves for the stored targets, clips tiny negative inversion errors to zero and evaluates the update with a stable softmax. Extremely small entries can underflow to zero. The initial relative error in the target reconstruction is below $10^{-7}$ in the vocabulary sweep. The finite checks and the exact recurrence proof cover different arithmetic. No claim follows for inverting merged low-precision weights, general language behaviour, the factual accuracy of a report or the spontaneous development of this feedback rule in a pretrained model.
