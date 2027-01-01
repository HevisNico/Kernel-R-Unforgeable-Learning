# Can the object drive the first motion?

[Timing and motion diagram](first-motion.svg) · [Verification script](first_motion.py) · [Expected output](first-motion-results.txt) · [Fixed read](fixed-action.md) · [Choice bound](choice-bounds.md)

The [previous result](choice-bounds.md#3-nine-motions-and-one-physical-sequence-of-fluctuations) allowed a witness to select the initial motion. What if the object itself moves the face at their first encounter? Can the four views still depend on the face, even when the operator cannot choose their signs?

**A conditional construction.** Three R firings each supply a current and a copy delayed by exactly one pulse width. A common shutter passes one of the two paths per firing. Their forces add on a single rigid face. Four velocity measurements there give eight distinct sign words. With the same realized propagation branches, every allowed instruction gives the same word on that face, even when the operator knows the branches and reacts to them. Changing only the mass distribution changes the answer for two of the eight branches.

No timing sign is wired to the sign reader. The path from the driving cells to that reader goes through the actual motion. The mechanics, the one scheduled opportunity and the bounds on external influence are additional conditions. The R equations alone supply neither a spontaneous random choice nor a human identity.

![An early and a late pulse drive opposite directions. Eight resulting translations give the eight disk words. With the same drive, two words change on a rim-weighted face.](first-motion.svg)

## 1. One opportunity, three firings

Distinguish the launch of the driving apparatus from the first interaction of the two faces. At a public time chosen independently of participants, a station checks whether a face is in the admission region of Section 5. There is one opportunity for this object in this experiment. Absence means refusal. Presence initiates the following schedule without another request. Protect the launch, propagation and shutter against substitution, additional launches, resets and timing choices by the participants.

Let $a=\log 4$, $D=11.3$, $\epsilon=0.005$. Three rested birth cells receive one simultaneous triple each, at times

$$
D-\epsilon\sigma_i+\xi_i,\qquad
\sigma_i\in\{-1,+1\},\qquad |\xi_i|\le0.001,\qquad i=1,2,3.
$$

A triple means one canonical pulse on each port. Use the fluctuating travel times of [PR 175](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/f222e0db2fac1cd4020c4928d85cbb05c5de11dc/papers/recursive-timing/punctuation.tex#L161-L174) with a common travel time for the three ports of a given cell. The branch $\sigma_i=+1$ is early. At a fixed realization of the three branches the errors $\xi_i$ may differ between instructions. They may even be chosen after the branches are disclosed. The condition that a command cannot select the physical propagation branch itself is essential.

The firing latency $f=0.66657325088\ldots$ is the first solution of $1.8 h(f)=0.9$, with

$$
h(t)=\frac{a}{a-1/2}(e^{-t/2}-e^{-at}).
$$

Use the [ordinary R emission](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/model/CELL.md), $p(t)=a e^{-at}$ for $0\le t<1$, zero elsewhere. Set the opening time $T=D+f+1$. The physical contact begins here. Until $T$ no current from these actuators reaches the face.

### An analogue conversion with no sign lookup

Each firing drives two opposing paths. The direct path acts in the negative direction. The positive path has an extra delay of one and a fixed transmission $\alpha=e^{-a(1-2\epsilon)}$. Put $u=t-T$. The net driving current in each channel is

$$
I_i(u)=\alpha p(u+\epsilon\sigma_i-\xi_i)
       -p(1+u+\epsilon\sigma_i-\xi_i).
$$

For $|u|\le0.002$ the first argument is strictly positive and less than one and the second greater than one on the early branch. On the late branch the first is negative and the second lies strictly between zero and one. Exactly one term is live. Substitution gives

$$
\boxed{I_i(u)=a e^{-a(1-\epsilon+u)}\sigma_i e^{a\xi_i}.}
$$

The leading edge of one copy and the trailing edge of the other yield the same magnitude profile. The identity holds on a whole interval. It uses no estimate of the actual firing time by the controller.

## 2. One physical motion supplies all four angles

Let the receiver be a uniform rigid disk of mass $m$, radius $R$ and moment of inertia $I_0=mR^2/2$. Let $J$ be a positive quarter turn. At the stationary opening, sample the actual surface velocities at four points $r e_j$ relative to the opening, with $r=0.9R$ and $e_j$ the successive coordinate directions, starting at $(1,0)$. Work in the orthonormal basis

$$
b_0=-J(e_0+e_1)/\sqrt2,\qquad b_1=J b_0 ,
\qquad b_{j+2}=-b_j.
$$

Choose a speed unit $V$. Fix three signed force directions and magnitudes by the columns below, expressed in $(b_0,b_1)$ coordinates.

$$
L_1=(5,3)/4,\qquad L_2=(1,-4)/4,\qquad L_3=(4,1)/4.
$$

The line of action of each linear actuator passes through the opening. Its impulse is proportional to its signed current, with the same time normalization on all paths. Divide by the common profile at zero for an ideal impact, or by its integral over $[0,0.002]$ for a finite drive. The total linear impulse and a separate, fixed angular impulse about the opening are

$$
mV u_\xi,\qquad u_\xi=\sum_i \sigma_i e^{a\xi_i}L_i,\qquad
K=I_0\frac{5V}{\sqrt2 r}.
$$

The angular impulse is a couple with zero net force. For a finite drive use the same normalized time profile for it. A reference cell with fixed triple arrival $D+\epsilon$ supplies that profile. Applying forces proportional to the currents requires a calibrated mechanical transducer. This is a proposed physical interface. We use the ordinary [planar impulse and angular momentum equations](https://ocw.mit.edu/courses/16-07-dynamics-fall-2009/67ff6b0726f53d06285e21f0261fe94e_MIT16_07F09_Lec23.pdf).

For the ideal calculation set $\xi_i=0$, write $U=\sum_i\sigma_i L_i$ and put the centre at the opening with zero prior velocity. The four site velocities in units of $V$ are

$$
v_j=U+\frac{\rho}{\sqrt2}Je_j,\qquad \rho=5I_0/I ,
$$

where $I$ is the actual inertia. Use the original [four views](circulation.md#2-four-views-of-a-single-motion) with the fixed axis convention OA, AB, BC, CO. Direct multiplication gives

$$
P_j=v_j\cdot v_{j+1}=|U|^2-\rho\,U\cdot b_j.
$$

Only the four measured signs are admitted into the first-sign circuit. The apparatus does not send the actuator settings, inertia or timing branches to this circuit.

| Early and late | $U$ | Uniform disk, $\rho=5$ | Rim-weighted face, $\rho=3$ |
| --- | ---: | :---: | :---: |
| − − − | $(-5/2,0)$ | ++−+ | ++−+ |
| − − + | $(-1/2,1/2)$ | +−−+ | +−−+ |
| − + − | $(-2,-2)$ | ++−− | ++++ |
| − + + | $(0,-3/2)$ | +++− | +++− |
| + − − | $(0,3/2)$ | +−++ | +−++ |
| + − + | $(2,2)$ | −−++ | ++++ |
| + + − | $(1/2,-1/2)$ | −++− | −++− |
| + + + | $(5/2,0)$ | −+++ | −+++ |

**Hold the drive fixed.** As in the [intervention comparison of PR 177](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/01ccd2ec320c5ffe348b90a1633a363a7daf986d/papers/return-continuity/continuity.tex#L171-L219), change one physical input at a time. Replace the disk by a rigid face of the same radius and mass with $I=5mR^2/6$. Keep the applied couple $K$ fixed. The resulting $\rho$ is 3. At $U=(2,2)$ two products change from $8-10=-2$ to $8-6=2$. The opposite translation changes the other two. Thus the same three arrivals can lead to different downstream actions. Inertia can be public. It is not a unique identifier. This comparison concerns two preparations. During a run the mass distribution must remain fixed.

## 3. Exactly how much motion can be tolerated?

For two nonzero planar velocities $v,w$, independently perturb each by a vector of norm at most $\delta$. The least such $\delta$ that permits an orthogonality tie satisfies

$$
\boxed{\delta_*^2(v,w)=
 \frac{(v\cdot w)^2}{|v|^2+|w|^2+2|\det(v,w)|}.}
$$

**Proof.** Write $w'=tJv'$ for the perturbed velocities. For fixed real $t$, the two error disks can cover the residual $w-tJv$ precisely up to radius $(1+|t|)\delta$. The case $v'=0$ is included by the limit as $|t|$ tends to infinity. Choose the sign of $t$ to agree with the determinant. With $A=|v|^2$, $B=|w|^2$ and $C=|\det(v,w)|$, minimize $(B-2Cz+Az^2)/(1+z)^2$ over $z=|t|\ge0$. The minimum is attained at $(B+C)/(A+C)$. Use $AB-C^2=(v\cdot w)^2$.

In the chosen basis the four rotational terms are $(\rho/2)$ times $(-1,1),(-1,-1),(1,-1),(1,1)$. The [exact check](first_motion.py) evaluates every row and adjacent pair, and constructs errors attaining each tie. The least squared radii over all 32 comparisons per body are

$$
\delta_{\mathrm{disk}}^2=81/872,\qquad \delta_{\mathrm{rim}}^2=1/13 .
$$

These give radii greater than 0.30477 and 0.277 respectively. Sign reversal requires passage through a tie. This is the exact threshold for independent site errors around the ideal vectors. A physical disturbance applied to the entire rigid body generally has fewer degrees of freedom.

## 4. A mechanical bound on the witness's influence

Here is one sufficient envelope. It is intentionally explicit about which controls the operator retains. Speeds are in units of $V$ and distances in units of $R$.

* The centre offset from the opening during the drive is at most 0.002.
* The combined contribution of initial motion and all other forces through the sample is at most 0.06 in centre speed and 0.04 in tangential speed at radius $r$. These are separate bounds, including any cooperating action. Other impulses count against them.
* Each velocity measurement may have an independent vector error of norm at most 0.16. Use the same fixed axes, sample sites and sign conventions as above.

In particular a bounded ordinary force cannot change the instantaneous momentum jump. It may change the velocity before impact, which is why the calculation includes the full prior motion.

The timing errors give $|e^{a\xi_i}-1|<0.00139$. The column norms sum to less than 3.521. Consequently $|u_\xi-U|<0.005$ and $|u_\xi|<2.84$. Let $d$ be the displacement of the centre from the opening. The moment about the centre of an impulse applied at the opening contains $-d\times mV u_\xi$. For the finite drive replace $d$ in this moment by its average weighted by the common force profile. The same norm bound applies. Since $r/R=0.9$, the error in tangential speed in units of $V$ is bounded by

$$
B_I=0.04+\frac{I_0}{I}\,2(0.9)(0.002)(2.84).
$$

At the sample, rotation acts at $r e_j-d$ relative to the centre. The full error at **each** site, including the independent measurement error, is therefore bounded by

$$
0.06+0.005+B_I+
\left(\frac{\rho}{\sqrt2}+B_I\right)\frac{0.002}{0.9}+0.16.
$$

This is below **0.284** for the uniform disk and **0.276** for the rim-weighted face. Both are strictly inside the corresponding tie radius. These inequalities are uniform over the allowed controls. They do not require a probability law for the operator's actions, timing residuals or measurement errors.

**Two meanings of the sampling time.** In the ideal impact model take the right velocity at $T^+$. The actual post-impact signs select the initial sensor directions in [the first-contact construction](first.tex). An ordinary finite force cannot generate a velocity jump. In the finite version open the shutter on $[T,T+0.002]$, measure at its end and start the sign circuit then. This version has a positive acquisition time. It does not give the ideal right velocity at onset. Neither version creates a fresh random bit out of a deterministic state at the mathematical instant $T$. The fluctuating routes have already fired.

## 5. Closing the withdrawal interval

A robust motion measurement alone would leave a choice to withdraw after seeing the timing. This section gives one explicit, restrictive sufficient geometry for the full episode. It also shows how much the construction asks of a physical implementation.

Use the stationary opening and the closed population of separated rigid faces from [the contact experiment](contact-continuity.md#1-what-must-be-physical). Set the minimum centre separation to $2R$. Assume the opening transmits fully whenever a face centre is within $0.01R$, with no independently operable shutter on the qualification routes. In the earlier experiment an operator could attenuate those routes at will. Keeping that option would retain a veto here.

Choose $V=10^{-4}R$ per model time unit. At launch require the centre to be within $0.001R$, before any new propagation signs are available for selection. Until impact, bound the centre speed by $0.06V$. During the drive and through delivery bound it by $3.1V$. This allows the added translation of less than $2.84V$. One sufficient way to obtain both speed bounds is to limit the initial linear momentum plus the integrated magnitude of all other forces through the sample to $0.06mV$. Allow a further external impulse budget of $0.20mV$ through the read. The drive direction is constant during the shutter interval and its profile is nonnegative, so at any time its cumulative impulse has magnitude below $2.84mV$. The triangle inequality gives $(0.06+2.84+0.20)V=3.10V$. Similarly, initial angular momentum plus the integrated magnitude of other torques about the centre through the sample can be bounded by $0.04IV/r$.

These mechanical limits must hold for the **actual face**. Measuring its location once cannot establish them. The estimates give no reason to assume these limits for a freely moving human body.

The drive starts before time 13. At every instant through the finite drive the centre offset in units of $R$ is at most

$$
0.001+10^{-4}(0.06\cdot13+3.1\cdot0.002)<0.002.
$$

Now run the [fixed-action circuit](fixed-action.md#2-three-distinct-dates) from the sign sample. Use the six-firing schedule and **fix** its second gap at $x=+0.002$ in every view by fixed delays. No additional coin is needed. The [unique live output proof](fixed-action.md#4-proof-of-the-unique-live-output) is pointwise and includes this value. Both its pair and its side identify the measured first sign. The decision occurs no later than $f+3.9+14.0926<18.66$ after the sample. Throughout this time the centre stays within

$$
(0.002+3.1\cdot10^{-4}\cdot18.66)R<0.008R .
$$

Thus every qualification pulse passes in full and the same face covers the four sites. The motion bound by itself already establishes continuing presence in this short experiment. The trains supply a consistency check. This conclusion requires no claim that the trains alone can compel a person to remain.

Use the station's protected routes, nonblocking treatment of incompatible port requests, fixed clock and one local actuator as specified in [the fixed read](fixed-action.md#2-three-distinct-dates). Direct the effect at the opening with total footprint, aim error and additional travel through completion at most $0.1R$. The full effect remains in the original face because $0.008+0.1<1$. Assume no redirection. Participants may share every record and exchange every portable device. They cannot replace the physical face in this geometry during the episode.

**Consequence.** Fix the admitted face, its inertia, the public launch and the realized three propagation branches. Even two instructions given before launch can lead to different voluntary velocities, different timing residuals and different corrections within the envelope. If both admit that face, both force completion with the same four labels, on the same scheduled read and on the same physical recipient. No later approval or fresh secret enters the comparison. The continuous trajectories and the initiator's motives need not agree.

## 6. What remains selectable?

The timing signs need no privacy for the deterministic result. If the three propagation branches are conditionally independent and fair given all pre-launch information and admission, the uniform disk has eight equiprobable words. Thus two independent episodes coincide in their word with probability $1/8$. The words are small public observations and carry no guarantee of personal secrecy. In particular a public observer who sees the arrival branches and knows the body model can predict the sign word before impact.

The timing restriction has a precise consequence. Suppose two distinct launch opportunities are offered. At the second opportunity the first word is already known and the next word is again conditionally uniform. Even if the date was chosen adaptively, the chance that the two potential words coincide is $1/8$ by conditioning on the history before the second draw. A fresh distribution at each date would therefore allow a change of **realized** word with probability $7/8$. This is why the single launch and absence of redraws are operational conditions. The present design does not derive a permanent ban on future launches from an R cell at rest.

There is also a limit to attribution. Exchanging the mass distribution above changes two words. Exchanging two otherwise identical faces with the same response law before admission need not change any word. A witness can follow someone else's order to appear or stay away. Nothing in the four outputs distinguishes voluntary participation from willing execution of that instruction. A freely copied result remains transferable. These are the [control](beneficiary.md#4-application-to-the-first-witness) and [receipt](receipt.md) questions. The measured physical response is robust to a specified range of control. It does not prove an inviolable personal key.

## 7. Reproduction

From this directory run

~~~sh
python3 -I -B first_motion.py --cell > actual-first-motion.txt
diff -u first-motion-results.txt actual-first-motion.txt
~~~

Python 3.10+ suffices without the option. The standard checks include exact rational tie witnesses, interval bounds and 4,096 finite-drive examples. In those examples the applied exponential force is integrated analytically. With gate width $w$, its mean application time is $1/a-w/(e^{aw}-1)$. The displacement due to that force is parallel to its impulse, so only the initial offset and the drift up to the mean time contribute to its moment.

The full run uses NumPy and SciPy. It samples 648 combinations of three native firings, timing residuals and dates using the [repository simulator](../../learning-manufacture/dichotomy/read-at-entry/cell.py). It also checks the reference firing, all four qualification trains and both terminal signs at fixed skew, then composes the outputs for the nine words occurring across the two bodies. The checks exercise the modules separately. They do not constitute a hardware experiment or a Lean verification.
