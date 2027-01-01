# Can a later order still choose the action?

[Four contact trains](contact-continuity.md) · [Two writes](random-contact.md) · [Bounds on control](choice-bounds.md) · [Checks](fixed_action.py) · [Expected output](fixed-action-results.txt)

An earlier experiment certifies which physical face can receive an effect. It lets the witness influence the date by changing contact. Here the last opportunity to withhold participation comes **before** a new fluctuation. The action date is fixed by the first trigger. After the last deliveries to the memory cells, all input ports remain occupied until the output is fixed.

**Result under the stated physical conditions.** One view uses four nominal R memory cells in addition to the qualification circuit and sign sources. During a common reading window exactly one of their four output currents is live. Its position identifies both the first sign and its relation to the second arrival. The same schedule works for all four views. Once the face qualifies, the witness cannot select a different output or withhold the local effect through any of the remaining allowed controls. Even a public fluctuation is sufficient.

**Boundary.** The witness can still act on a prior instruction, choose an available first motion or withhold qualification. The [companion proof](choice-bounds.md) quantifies the conflict between retaining that motion and making all earlier instructions ineffective.

![In this example the first sign is positive and the second delay is negative. Only crossed A has begun firing during the common read.](fixed-action.svg)

## 1. Hold the physical arrival fixed

[PR 177, page 4](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/01ccd2ec320c5ffe348b90a1633a363a7daf986d/papers/return-continuity/continuity.tex#L171-L219) changes the local record while holding the arrival fixed. Here change the instruction. Preserve the actual registered trigger, the four first signs, the preparation and the same future exogenous fluctuations at the same physical times. Allow the instruction to change the cooperative witness's movements, shutter losses and later port requests.

Compare two executions **that both qualify**. We require the same four output labels at the same scheduled read, with a local effect on the original face in each execution. We also require that, after qualification, every admissible continuation completes the action. The service is the labelled local effect. Exact coordinates, all earlier pulse dates, private intentions and downstream uses of the outcome are outside that definition.

The qualification decision is allowed to differ under instructions received before it. This matters for the probability calculation in Section 5.

## 2. Three distinct dates

Use the [four interleaved trains](contact-continuity.md#2-timing-circuit) on the same opening, including its initial coverage at the registered $0^+$. Use six firings per train, true terminal tolerance $E=0.004$, $P=1.95+f$, $H=P/4$, where $1.8h(f)=0.9$ and $f=0.66657325088\ldots$. Preserve the physical opening, sign routes and single launch. A clean contact qualifies.

Split each incident sign to the ordinary [first-sign sources](silent-contact.md#1-from-the-first-motion-to-a-silent-write) as well. The active source fires at $f$. Add a fixed 3.9 time units before the memory release. **Every time in the table is relative to that release**, independently of the actual dates of qualification.

| Model time | Event | What can still change |
| --- | --- | --- |
| $3H+5P-3.9+[0,E]\subset(11.14529,11.14930)$ | The last required firing qualifies the original face. Refuse on failure. | The random arrival has yet to form. No later request is needed. |
| 11.16 to 11.26 | A paired propagation fluctuation develops on the protected long routes. | Its realized value may be public. The same arrival goes to both pairs. |
| 13.62 | All copies needed for the output are already inside the memory cells. | Every port may receive new requests subject to the ordinary single-slot rule. |
| 14.0914 to 14.0926 | The station reads the output at 14.092 with at most 0.0006 timing error. | The same one of four currents is active throughout the window. |

**Physical boundary.** Keep the output module in the verifier. The station must enforce its qualification decision once, prevent resets and protect the scheduled routes through the last delivery. The subsequent fluctuations and memory firings can occur even on refusal. Only successful qualification enables the external effect. It must retain the clock, the output connections and control of the local actuator. Witness equipment, records and instructions may all be shared. The fluctuation is allowed to be public as soon as it occurs. The model requires that participants cannot choose, delay, relabel or redraw it. These are assumptions about apparatus. These conditions need separate physical justification. The 0.0006 allowance covers reading time only. Fabrication errors, pulse distortion and uncontrolled delay drift are outside the calculation.

In particular, between qualification and 13.62 the station must actually carry out the scheduled transmissions. From 13.62 to the read, the exclusion of extra input follows from occupied slots. In the [reference event semantics](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/model/CELL.md) a due delivery to a busy slot blocks the execution. The proof quantifies over complete admissible executions. For eventual delivery under arbitrary requests use an input interface that discards conflicting requests without stopping physical time. The theorem does not guarantee availability under destruction, power loss or a stopped clock.

## 3. Four cells and one physical fluctuation per view

For one view let the incident sign be $s\in\{-1,+1\}$. Prepare two pairs A, B by the [public birth schedule](random-contact.md#2-public-preparation-from-birth). Write

$$
a=\log 4,\quad h(t)=\frac{a}{a-1/2}(e^{-t/2}-e^{-at}),\quad
g h(L(g))=0.9 .
$$

At rest the gains on ports 0, 1, 2 are $0.3,G=1.2e^{0.6},B_2=0.3e^{1.8}$ respectively. Recovery is capped at 1.10. Its duration is $C=1+\log(5/2)/1.10$ after each firing.

Write $p=0.010$. The first two port 2 arrivals in **each** pair are at $1-ps/2$ on A and $1+ps/2$ on B. The second two are generated by a single signed time difference $x=MR$, where $R\in\{-1,+1\}$ and $0.001\le M\le0.004$. This support is a source condition. There is no rejection of inconvenient magnitudes. Split each long arrival after the fluctuating segment, with the same downstream timing on both copies.

| Pair label $b$ | Second arrival on A | Second arrival on B |
| --- | ---: | ---: |
| Direct $+1$ | $11.3-x/2$ | $11.3+x/2$ |
| Crossed $-1$ | $11.3+x/2$ | $11.3-x/2$ |

As in the [two-write experiment](random-contact.md#3-what-the-pair-writes), the first two firings on each cell send one crossed echo to port 1 on the opposite cell of that pair after 0.600. Only those two firings send echoes. There is no connection between pairs after the split.

**Additional local copies.** Split each second arrival at its own receiver. Feed port 2 immediately, ports 0 and 2 after $L(B_2)+C-0.55$, and port 1 after $L(B_2)+C-0.19$. These delays are constants fixed at construction. No controller waits to see a gain or a firing.

If the long copy arrives at $t_i$, the second FIRE occurs at $F_i=t_i+L(B_2)$, followed by reopening at $R_i=F_i+C$. The copies on ports 0 and 2 therefore start at $R_i-0.55$ and the one on port 1 at $R_i-0.19$. The old port 2 pulse and its sensor cycle end by 12.552. The old echo pulse expires before 13.556, before the next port 1 input. Its sensor cycle is still in progress. Both new outer inputs start after 13.234 and the new central input before 13.599. At 13.62, all three slots remain occupied through 14.23 on every cell. No new request can change a current during the read.

## 4. Proof of the unique live output

For one cell let $r$ be the signed first gap from its own firing to its peer's and $q$ the second such gap. On A these are $(ps,bx)$ and on B they are $(-ps,-bx)$. Put

$$
\lambda=a/0.15,\qquad e(q)=1.85-C+q,\qquad
w(r)=0.2(e^{\lambda e(r)}-1).
$$

The first echo has already raised the port 1 gain to $g_0=G\exp(w(r))$. The second echo's ERROR ends $e(q)$ after reopening, between 0.013 and 0.022. That sensor is already busy when the new central input arrives. Its old cycle continues. The new input cannot generate another ERROR before the read. The new outer sensors also cannot reach ERROR before the read. The rate is capped and the [energy estimate](random-contact.md#2-public-preparation-from-birth) keeps the gate open.

At age $u$ from reopening, up to the next FIRE, the central gain is therefore

$$
g(u)=g_0\exp\left[0.2 e^{\lambda e(q)}
  \left(1-e^{-\lambda\min(u,e(q))}\right)\right].
$$

Write $g_\infty=g_0\exp(w(q))$, $H_0=(0.3+B_2)e^{-0.55a}$ and $J=e^{-0.19a}$. At reopening the remaining tails have exactly these attenuation factors. The main excess before firing is

$$
Q(t)=\int_0^t a e^{-au-(t-u)/2}\left(H_0+Jg(u)\right)\,du .
$$

With $K=H_0+Jg_\infty$ we have

$$
Kh(t)-aJ e(q)(g_\infty-g_0)\le Q(t)\le Kh(t).
$$

The correction bounds the entire initial interval on which the gain is still changing. Evaluate the inequalities on either side of 0.9 to bracket the first crossing age $\ell(r,q)$. The upper enclosure increases up to age one, excluding earlier crossings. The lower enclosure establishes firing before any relevant slot expires. At fixed positive age the expression for $Q$ before firing increases strictly in either gap. Thus $\ell$ decreases in each.

In pair $b$, let $z=bsx$. The cell on side $s$ (A for $+1$, B for $-1$) has $r=p$ and $q=z$. With $R_0=11.3+L(B_2)+C$ the two output onset times are

$$
T_+(z)=R_0-z/2+\ell(p,z),\qquad
T_-(z)=R_0+z/2+\ell(-p,-z).
$$

The first decreases in $z$ and the second increases. [Rational interval checks](fixed_action.py) at the four endpoints give the following bounds over the complete support.

| Output | Earliest lower bound | Latest upper bound |
| --- | ---: | ---: |
| $T_+$ when $z\ge0.001$ | 14.08718 | 14.09129 |
| $T_+$ when $z\le-0.001$ | 14.09270 | 14.09638 |
| $T_-$ for either orientation | 14.09931 | 14.10872 |

Previous pulses have expired. Each new FIRE lasts one full unit. Exactly one pair has positive $z$, so throughout the reading window the sole live output has

$$
\boxed{\text{pair } b=sR,\qquad \text{side }s.}
$$

Both possible relative signs give an actual pulse. For example, with $s=+1$ and $x=-0.001$, the nominal crossed A pulse starts at about 14.090835. Direct A starts at about 14.092964, after the window closes. This uses a fixed gate on the physical outputs. No later challenge, internal gain measurement or interpretation of silence as a successful response is needed.

### Delivery to the original face

Apply the [recipient theorem](contact-continuity.md#5-from-a-timing-inequality-to-the-recipient) up to qualification. Keep its continuous separated bodies, opening and local delivery assumptions. The final reading can occur less than 2.948 after the last qualifying event. For effect radius $b_0$, aiming error $\eta$, actuator latency through completion $\tau$, speeds $v,w$, range $r_0$ and separation $d$, require

$$
r_0+b_0+\eta+(v+w)(2.948+\tau)<d/2 .
$$

This stronger motion allowance covers immediate withdrawal after qualification. Direct the local effect at the opening without requiring a second contact or a later permission signal. A transferable plate would certify only that plate. The model requires a direct physical effect on the measured face.

## 5. Which decisions remain open?

**After a fixed first motion.** Use the same physical fluctuations in both executions. On any two successful histories the same cells are live on the same schedule. A qualified execution needs no further agreement. The construction has moved the last veto earlier. It has not identified who exercised it.

**Before the fluctuation.** For a probability statement assume the four orientations $R_j$ are jointly uniform conditional on the entire history through qualification, including instructions, signs, timing, advice and the decision itself. This could be modelled by the signs of four independent symmetric continuous increments on $[11.16,11.26]$ and a fixed public magnitude of 0.002. This law is an assumption on propagation. Nothing requires secrecy after the increments occur.

For each qualified history the vector of relative labels $Y_j=s_jR_j$ is then uniform over sixteen possibilities. A target chosen before the increments has conditional probability $1/16$. This is a statement about selection of the output. It gives no bound on impersonation and no secret after disclosure. If a later veto were allowed after seeing the outcome, a participant could complete only on a target. More generally, for a uniform potential outcome and completion probability $p_0>0$, any such selection obeys
$\Pr(Y=y\mid\text{complete})\le\min(1,1/(16p_0))$ by inclusion. Selecting the target first and filling any remaining quota attains the bound.

**Before the first motion.** Now allow a different first sign $s'$ while keeping the same trigger and the same fluctuations. Every changed sign reverses its relative label on every shared realization. Yet each relative word still has exactly the same probability as before. Thus looking at the frequencies alone can miss a change on every trial. This conclusion about frequencies concerns the relative labels, excluding the side labels that also reveal the first signs.

The full personal requirement remains unresolved. A witness who follows a prior instruction can produce the same physical behavior as a witness acting independently. The [control criterion](beneficiary.md#4-application-to-the-first-witness) still applies. The [quantitative companion](choice-bounds.md) asks what can be proved when instructions really do change the first motion.

## Reproduce

From this directory run

~~~sh
python3 -I -B fixed_action.py --cell > actual-fixed-action.txt
python3 -I -B choice_bounds.py --lp >> actual-fixed-action.txt
diff -u fixed-action-results.txt actual-fixed-action.txt
~~~

Python 3.10+ suffices without the options. The full checks use NumPy and SciPy. The memory trials run the [unchanged simulator](../../learning-manufacture/dichotomy/read-at-entry/cell.py) on sixteen four-cell cases. The aperture trials reuse the earlier attenuator extension. The code checks the two modules and their timing inequalities separately. There is no simulation of a human, a noisy physical device or a complete actuator. The analytic proofs are proposed for review.
