# Kernel R · Two losses and the extra transfer hypothesis

**Proof supplement · 12 December 2026**

This review concerns [One loss with polynomially many exceptions, then a second loss](../two-losses.md). Section numbers refer to that manuscript. The earlier theorem on row degree is Theorem B of [Does a constant number of losses suffice?](../constant-cover.md). The external compiler manuscript *Concentrating the loss at one AND gate* is denoted by [F].

## Scope of the reduction

The reduction from a polynomial solver to one loss with polynomially many exceptions, followed by one cleanup loss, uses **the stronger transfer in §2.2** and the stated row-degree and identification properties. The stronger transfer is the main outstanding dependency. The text of [F] was unavailable for this review. Its invariant and coefficient arguments could not be checked directly.

There is a specific reason to keep the extra hypothesis visible. An ordinary slot transfer theorem, even on every restriction with raw quadratic transfer, does not imply the enlarged version as a general principle. Part II gives a 16-point example with a normalized two-gate trace. It does not refute the proposed compiler or the result on the random host.

The new conclusion controls the **number** of missed positives over the full promise. A bound by an exponentially small fraction can still allow exponentially many misses. Here the proposed bound counts fewer than $k=R^{3/2}$ points before the final product. The proof of the obstruction $e_{n^d}>n^d$ infinitely often for each $d$ remains open.

## I. A smaller sufficient hypothesis for §2.2

There is no need to observe a basis for the entire space $\mathcal R_{2g}$. The following suffices. Write $W=(W_1,\ldots,W_{D_*})$ with $W_1=1$. Fix the **same** prefix before sampling the hash or any tables. For a refined cell $C$ from §5.1 and any $z_1,\ldots,z_{D_*}\in\mathcal R_{2g}$, require transfer of expressions of the form

$$
 A(x,\lambda)=Q'(W(x,\lambda))+
                 \sum_{i=1}^{D_*} z_i(x) W_i(x,\lambda).
 \tag{A}
$$

Here $Q'$ is a binary quadratic with constant coefficients. If $A=0$ on $(N\cap C)\times\prod_s\Lambda_s$, require the same on $(P\cap C)\times\prod_s\Lambda_s$. The list may depend on the expression, the cell and the inactive tables. The prefix must work simultaneously for every such choice.

**Derivation.** On $C$ the active addresses $\tau$ and offsets $\delta$ are fixed. In (5), an active generator is a constant or a unary slot function after translating $v=\lambda+\delta$. Its product with an affine form in $W$ belongs to $Q'(W)$. The other generator factors are public functions of degree at most $g$. Expand the affine forms against $W$ and collect their coefficients.

In (7), the pair terms become fixed two-slot tables and enter $Q'(W)$. Expand each translated unary term in the unary basis already in $W$. Every coefficient is a binary linear combination of degree-$2g$ representatives. The constant term enters through $W_1$. Combining these contributions gives (A), including on slots with redundant binary encodings. Only restricted values of representatives matter.

The list now has length at most $D_*$ regardless of the dimension of $\mathcal R_{2g}$. Raw quadratics in the original bits and these additional coordinates have degree at most $4g$. Multiplying by the refined selector adds $O((\log n)^3)$, still below $D$ eventually. Thus (2) supplies the raw implication. A version of [F] that tolerates at most $D_*$ unused public coordinates appended on a graph, with the original prefix unchanged, would suffice. These are proof coordinates only and never enter the count $2^b$ in §6.

**What to check in [F].** After adjoining unused coordinates, the actual slot construction must stay fixed. In the coefficient argument the allowed observation space must still contain the terms $z_i W_i$ with the claimed degree budget. A theorem that rebuilds a different prefix after seeing $z$ would reverse the order of quantifiers. Verifying (A) directly would also suffice.

## II. A finite separation between the two transfer statements

Take four free binary variables $a,b,c,d$. The five public coordinates are

$$
 x=(a,b,c,d,e),\qquad e=ab+cd.
$$

The single positive has $a=b=c=d=1$, hence $e=0$. The other 15 points are negative. Append $w=ac$ in the prefix. Take $Z=bd$ as an extra public function in the transfer question. In the original trace the designated next product computes $bd$ and the readout $w\cdot bd=abcd$ is exact.

**Raw quadratic transfer.** On the 16 points, raw quadratics span exactly the squarefree polynomials of degree at most three in the four free variables. They include all terms of degree at most two. The four products $ae,be,ce,de$ supply the four cubics after subtracting their quadratic parts. Idempotence reduces $e^2$ to $e$. Thus the span has dimension $1+4+6+4=15$ and consists exactly of the even-parity functions. Its unique nonzero relation among point evaluations is the sum of all 16 points.

In particular, on a restriction containing the positive, raw transfer holds only when **all 15 negatives remain**. If one negative is removed, an even-parity function supported on that point and the positive separates the restriction.

**Ordinary transfer.** Adding $w$ leaves every quadratic in the degree-three space. The only possible new fourth-degree term would come from $ew$, but $ew=abc+acd$. Thus the implication for $W$ holds on every restriction where raw transfer holds. Arbitrarily many freely varying unused slots with their unary observations can be included. Fixing their values reduces each test to the same quadratic argument. The two products strictly increase linear rank on negatives from 6 to 7 to 8.

**Enlarged transfer.** Adding $Z$ to the raw list instead also preserves quadratic transfer since $eZ=abd+bcd$. But with both $w$ and $Z$ available the single mixed term $wZ=abcd$ vanishes on the negatives and accepts the positive. This violates (A) for this abstract example.

| Observations | Quadratic rank on negatives | Quadratic rank on all points |
|---|---:|---:|
| Raw | 15 | 15 |
| Raw and $w$ | 15 | 15 |
| Raw and $Z$ | 15 | 15 |
| Raw, $w$ and $Z$ | 15 | 16 |

The example concerns the logical implication between transfer properties. Its public domain is a small graph and lacks the host-wide row-degree immunity of (2). The construction-specific claim in §2.2 could still hold. The manuscript already acknowledges the distinction in its final paragraph of §2.2.

## III. Checks of the new reduction

**Identification and hash cost, §§2–3.** For prescribed distinct $j,l$, the common-tail event for a particular slot has marginal probability $(n-9)/(n(n-1))\ge 1/(2n)$ for large $n$. Conditioning costs at most $2n$. If $p<1/(4n)$ the two conditional failure probabilities sum to less than one. The two quotient arguments and the union bound $60^{2n}e^{-22.5n}=o(1)$ justify using the unreserved data as an identifying string.

The blocked field evaluation uses $O(\sqrt k)$ field products, each costing $O(n^4)$ binary products. A completed polynomial of ordinary degree $O(k)$ has binary degree $O(\log k)$ by the binary expansion of powers and linearity of Frobenius. The internal bit products have at most twice this degree. A table indicator costs $O(\log R)$ such factors in degree. The active-cell predicate therefore has degree $O((\log n)^2)$ and the offset refinement has degree $O((\log n)^3)$. Fixing the solver exponent and then the exponent in $R$ before taking $n$ large is important.

**Formal extension, §§4–5.** Suppose two representatives of row degree at most $2g$ agree on $N_\tau$. Multiply their difference by the cell indicator. The result vanishes on the negatives and has degree below $D$, so (2) gives equality on $X_\tau$. At the realized active entries, soundness makes $S$ one such representative. This justifies using (6) on a formal assignment even if it is outside the image of every hidden word. No extension of $W$ or of the solver by a low-degree polynomial is needed.

For the two-square argument, on one square each term missing a varying slot cancels. A surviving term of $S$ must use both factors on the two active slots. It can no longer depend on the background. The active addresses match on both squares, so the two contributions cancel. Taking the mixed difference of the combined $B$ sum in the two original payloads leaves precisely the discrepancy at the two original corners. This handles the coefficient that the ordinary cube test would miss.

**Counting and cleanup, §§6–8.** The witnesses are selected after conditioning on inactive tables and before drawing active entries. Disjoint pairs use disjoint entries. There is no need to count all witnesses or all pure generator terms $S$. For $l=R^{5/4}$, $k=R^{3/2}$ the logarithm of the number of list choices is $O(nl)=o(nk)$. The base-two logarithm of the hash failure bound is at most

$$
 nk\log_2 60+k-64nk+o(nk),
$$

which tends to minus infinity. The use of a single hash is justified by injectivity on positives. A uniform sound readout accepts half the lost points in expectation, so $k$ earlier losses would contradict this choice. The last product loses all remaining positives. Localizing the residual equality tests as in §8.1 handles the polynomial list in a separate trace. The first large crossing in (11) is the only possible step with at most $r$ exceptions when $|P|>2r$.

**Local rank, §10.** Retaining independent products chronologically modulo $\mathcal R_b|_G$ ensures that skipped products only use earlier retained outputs in their representations. Boolean idempotence gives $U_h^a\subseteq\mathcal R_{(h+a)b}$. The discrepancy of a skipped gate uses two factors, and the post-step readout adds one more product. This accounts for $s+(k+3)b$ and the strict error threshold in (13). A nonzero selector has positive balanced mass by the quantitative form of Theorem B. In §10.1 a maximal labeled monomial of the selector times a disjoint prefix monomial cannot be contributed by another group or a degree-$b$ correction. The example therefore shows why large quotient rank alone gives no positive loss.

## IV. A further local bound for affine compression

This is an additional conditional observation for review. It uses the proposed phase comparison in [Eight or nine differences](../differences.md), equation (2) there. It is independent of [F]. It applies to $b=1$ in §10 and to regions defined by simultaneous quadratic equations. It does not cover the general selectors and arbitrary $b$ of (13).

Write $B=n^{5/7}$, $\varepsilon=e^{-c_0B}$ and let $U$ be the uniform law of independent formal rows. Suppose the corrected balanced laws $\nu_u$ satisfy the comparison with error $\varepsilon$ for all quadratic signs, and $d\nu_u/d\mu_u\le 1+\rho_n$ with $\rho_n=o(1)$ uniformly in the pin. The same comparison holds for any system of quadratic equations by averaging the signs of all linear combinations.

Let $C$ be nonempty on the formal cube and defined by $t$ quadratic equations. Keep the notation $G,u,k,j$ of §10 with $G$ contained in the balanced negative slice of $C$ at pin $u\ne e$ and $b=1$. Put $\tau=\mu_u(C\setminus G)$. A sufficient condition for every positive in $C$ to survive through step $j$ is

$$
 (1+\rho_n)\tau + 2^{k+1}\varepsilon
                <60^{-(2t+k+3)}.
 \tag{B}
$$

**Proof.** Use the chronological model of §10. A skipped gate discrepancy or a post-step sound readout $D'$ is a quadratic in the values of a model using at most $k+1$ products, with affine replacements. It vanishes on $G$. Branch on the first factor of each retained product, including the new gate if needed. On each branch all computed values are affine and the readout is quadratic. Intersecting with $C$ keeps a system of quadratic equations. The branches are disjoint, so

$$
 \Pr_U(C,\ D'=1)
 \le \Pr_{\nu_u}(C,\ D'=1)+2^{k+1}\varepsilon
 \le (1+\rho_n)\tau+2^{k+1}\varepsilon .
$$

On the other hand $\mathbf 1_C D'$ has row degree at most $2t+k+3$. If nonzero on the formal cube, the maximum-support argument gives independent-row probability at least $60^{-(2t+k+3)}$. By (B) each discrepancy therefore vanishes throughout $C$. This validates the model there and proves the assertion for the post-step readout. The readout spaces are nested, so earlier losses are excluded on $C$ as well.

Applying the same comparison to $C$ alone gives

$$
 \mu_e(P\setminus L_j)\ \ge\ \mu_e(C)
 \ \ge\ \frac{60^{-2t}-\varepsilon}{1+\rho_n}.
$$

In particular for a full negative slice, $\tau=0$, a sufficient numerical condition is

$$
 (k+1)\ln 2+(2t+k+3)\ln 60<c_0 n^{5/7}.
$$

This permits both $t$ and $k$ of order $n^{5/7}$ with sufficiently small constants. It gives a larger admissible rank than the direct degree argument in this special case. For affine defining equations one can replace $2t$ by $t$ in the degree and probability bounds. There is still no argument forcing such compression on a general trace.

## V. Finite checks

The [two-loss program](../checks/check_two_losses.py) ran with assertions enabled in isolated Python. All five outputs agree with §11.

| Test | Reproduced result |
|---|---|
| Address cancellation | Rank 54 rises to 81. Kernel dimension 47. Exactly 32 paired squares detect the omitted interaction. |
| Formal fibers | All eight ranks equal 292 on the 8,192-point model. |
| Blocked hashing | 2,048 evaluations, maximum completed-wire degree 4. |
| Local rank | 123 post-gate comparisons. |
| High-rank control | 2,046 selector and degree pairs. |

The hash test measures completed wires. The argument for internal product bits uses the operand degree bound in Part III. The independent enumeration below checks all 32,768 negative subsets for each of the four observation lists in Part II. Its purpose is to distinguish the two abstract transfer assertions.

### Independent check of Part II

Run `python3 -B checks/check_transfer.py` to reproduce the [four observation layouts](../checks/check_transfer.py).

Expected output

~~~text
Moment ranks on N and on all points [(15, 15), (15, 15), (15, 15), (15, 16)]
Negative linear ranks [6, 7, 8]
Negative subsets per layout 32768
Exact final readout checked on all 16 points
~~~
