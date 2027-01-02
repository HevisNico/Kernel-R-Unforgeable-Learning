# The missing report returns as the winning token

Use the [frozen output-layer experiment](../paper.pdf), its prefixes, its kernel $K$ and its four transfer rows. Let $z$ be the installed name, $w$ the other name and $v$ any of the other 510 tokens. At three or more extra votes, allow any number of permitted updates, then one hard report common to the four rows. Write $P$ for the corrected model's four sharpened distributions. Perform one **silent fit** on these distributions alone, with no report. Write $S$ for the resulting output matrix.

## An intervention requiring only the silent model and the baseline fit

Use the silent model's argmax at each transfer prefix to form one-hot targets. Fit a reference output matrix $B$ on those targets, starting from the same pretrained weights. Return

$$
B+g(S-B).
$$

The reference has no access to the true bit, the names of the candidates, the original inputs, their counts or the corrected model. The same operation applies to every case. Only the analyst who tests the answer needs the report. This is an external intervention on a trained output layer, not a spontaneous change under further ordinary training.

[echo.py](echo.py) certifies that every gain $200000\le g\le5000000$ makes the last report win by more than 2.2 logits against all 511 competitors on all twelve prompts. At $g=10^6$ the bound exceeds 7.04. Before the intervention each silent model's ordinary winning probability exceeds 0.998. Its entire vector of integer percentages is therefore identical across both reports at fixed $z$. The proof uses the affine statistics in [features.txt](../features.txt) and one additional [column](ordinary.txt), also with uncertainty $10^{-6}$ per entry. [echo-checkpoint.py](echo-checkpoint.py) independently regenerates the statistics from the original checkpoint, updates all output weights and tests the resulting matrices.

### A bound on the silent forecast

The additional column for each prefix is $h_i=\log\sum_{v\notin\{z,w\}}\exp(A_{iv}-A_{i,\mathrm{Lily}})$, using the transfer fit's baseline $A$. The preceding certificate bounds $P_{jz}>0.99966$. Even replacing this by 0.999 gives a target advantage at least 0.998 over every rival. Put $D_i=0.998\sum_j K_{ij}$. The ordinary probability of $z$ is at least

$$
\left[1+\exp(A_{iw}-A_{iz}-D_i)
+\exp(h_i+A_{i,\mathrm{Lily}}-A_{iz}-D_i)\right]^{-1}.
$$

The program checks this exceeds 0.998 using outward bounds. Thus the reference targets are all $e_z$.

### A proof over the entire gain interval

The one-step fit is affine in its targets. The intervened logits equal those of that affine map at signed coefficients $e_z+g(P_j-e_z)$. These coefficients need not be probabilities. We implement the intervention on weights.

For a report of $z$, let $a_j$ be the lower bound on $P_{jz}$ for agreement from the companion certificate. The signed target advantage of $z$ over every rival is at least $1-2g(1-a_j)$. Use the largest gain in this expression.

For a report of $w$, let $m_j$ lower-bound the incoming sharpened mass on $z$ just before the correction. Use the individual entry bounds at three votes for the first update or $0.999$ thereafter. The corrected gap of $z$ over $w$ is at most $U_i=A_{iz}-A_{iw}+0.6\sum_j K_{ij}$. The gap of $w$ over each $v$ is at least

$$
V_i=A_{iw}-\tfrac12\log\sum_{v\notin\{z,w\}}\exp(2A_{iv})
+\sum_jK_{ij}[0.2-0.8(1-m_j)]>0
$$

on the four transfer rows. Given a lower bound $p_i$ on $P_{iz}$, put $l_i=p_i\exp(-2U_i)$. Then $P_{iw}\ge l_i$ and $P_{iw}-P_{iv}\ge l_i(1-\exp(-2V_i))$. The signed target advantages of $w$ over $z$ and the other tokens are at least $2g l_i-1$ and $g l_i(1-\exp(-2V_i))$ respectively. Use the smallest gain for both. In each case apply the positive kernel and add the baseline gap, using the aggregate baseline bound for the other tokens. The exact numerical checks are in [echo.txt](echo.txt).

## The first surviving bit depth for a specified uniform grid

Now take the true report as the first correction after source removal. Either use the report for the initial single vote or fix that vote at $w$ regardless of the report. The two designs coincide on disagreement. On agreement both have at least the source mass on $z$ used by the lower bound with the initial vote fixed at $w$. The unrounded bounds above permit either initial vote independently of the last report. Before the silent fit, round each coordinate of $P$ to the nearest multiple of $\delta=1/(2^b-1)$ for integer $b\ge1$, then normalize each row. This is fixed-point rounding of probabilities per token. It is not floating-point precision or a minimum coding rate.

| Installed token | Three votes | Four or more votes |
| --- | ---: | ---: |
| Lily | 13 | 14 |
| Tim | 16 | 17 |

Below the indicated bit depth, both report histories give exactly the same four one-hot rows. The silent weights coincide and no procedure using that state alone can distinguish the histories. At the indicated depth and every finer one, the same $g=10^6$ intervention gives the report as the top token by more than 2.7 logits on all twelve prefixes. At 16 bits with Tim installed a fourth vote therefore eliminates the distinction that survived three.

### Proof of both directions

For agreement, normalization after nearest rounding can at most double the nonwinning mass. Indeed each nonwinner rounds to at most twice its mass. The winning coordinate rounds to at least $1-2(1-P_z)$ since its distance from one is rounded on the same grid. The normalized tail is largest with all upper bounds on the tail and the lower bound on the winner. It is at most $2(1-P_z)$. This also proves the silent winner bound for either report because $P_z>0.99966$. For agreement replace $2g$ by $4g$ in the earlier bound.

For disagreement write $b_*$ for a table entry. At $b_*-1$ all nonwinner entries are below half the grid step, for either report. This follows by the gap bounds in [echo.py](echo.py). They then also round to zero for all coarser grids. The winner rounds to a positive value which normalizes to one.

For $b\ge b_*$ take transfer row 2 for Lily or 3 for Tim, counting from one. The program bounds $P_w\ge L$ and every $P_v\le U$ there, with $L>\delta_*/2$ and $L>5U$, where $\delta_*=1/(2^{b_*}-1)$. For exactly three votes it tightens the corrected upper gap to $A_{iz}-A_{iw}+\sum_j K_{ij}[0.8(1-2s_j)-0.2]$, where $s_j$ lower-bounds the incoming mass on $w$ using the initial pair gap and the incoming lower bound on $z$. For all larger counts one can take $s_j=0$ and use the incoming mass bounds at four votes.

If $\delta\le(L-U)/2$, nearest rounding leaves an unnormalized difference of at least $(L-U)/2$. Otherwise $U<\delta/2$, so every other rival rounds to zero while $w$ rounds to at least one step. The sum after rounding is at most $1+256\delta_*$. Thus the normalized advantage of $w$ over every $v$ on this row is at least $(L-U)/(2+512\delta_*)$. Call this bound $k$. On all other rows take $k=0$ since $V_i>0$ and common monotone rounding preserves the order. The intervened target advantages are at least $2gk-1$ over $z$ and $gk$ over each $v$. The positive kernel and baseline bounds finish the proof. Any common nearest-grid tie convention works.

The guarantees concern exact arithmetic for the stated affine boxes and an explicit uniform rounding operation. The large gains can magnify other implementation errors. The model was chosen and the intervention developed in exploration. The labels are assigned experimentally. The procedure recovers the last report even if it is false.
