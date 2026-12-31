# Can the witness hand over every device and still be the only physical recipient?

[First contact](first-origin.md) · [Reciprocal reading](paired-read.md) · [Control](beneficiary.md) · [Receipt](receipt.md) · [Reproduction script](witness_path.py) · [Expected output](witness-path-results.txt)

Imagine four identical bodies at the corners of a square. Each moves to the next corner. The reader passes to the body now at the first contact site. Can a station still direct one local action to the original body?

![Four unmarked faces turn by a quarter circle. The first face ends at the upper left and the equipment at the upper right.](witness-path.svg)

*Three frames from Section 5 with exact centres. The outline shows the inferred correspondence. It is invisible to the sensors.*

**Conditional answer.** Yes, if the verifier also observes anonymous positions often and accurately enough. The measured contact site locates the body whose four material velocities trigger R. No identifying feature needs to remain on it. We derive a sharp sampling bound, including bounded observation errors. The bodies may cooperate, exchange places, give away both R devices and disclose every record. The decision concerns a physical recipient.

**The strict personal claim fails in this interface.** If the first body can remain present while someone else controls every device, the observations below do not determine who gave the order. A value that the recipient can freely copy also remains shareable. Section 6 gives the two distinct arguments.

## 1. What connects the first motion to the final action?

Use $n\ge2$ unmarked bodies with circular faces of radius $d/2$ in a plane. Their centres move continuously with speed bounded by $v$ and stay at least $d$ apart. More precisely, the centre paths are $v$-Lipschitz. Bodies can turn, touch at the boundary and pass one another. Assume the same population throughout, with no splitting, merging, substitution or unobserved entry. No controller or device is required to remain with any particular face.

The verifier gets a sequence of synchronized frames from its own physical measurement of the scene. Each frame contains exactly one point per centre, in arbitrary order, with Euclidean error at most $\varepsilon$ per point. Errors may be coordinated. The reports may be public. The verifier must have an intact measurement channel and a local actuator independent of the handed-over equipment. This is an addition to the [cell equations](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/model/CELL.md).

### First contact at $0^+$

Take the single-head version of the [simultaneous input construction](first-origin.md#3-a-rank-already-present-in-the-first-direction). There is one object and one reader. The head index is constant. The number $n$ here counts moving bodies, independently of the number of devices.

The head samples material velocities at $c+a e_j$, with $a>0$ and $e_j$ the four successive unit coordinate directions around a square. Require an initial reported point $z_0$ satisfying

$$
\|z_0-c\|+\varepsilon+a<d/2.
$$

All four sites are then strictly inside the same face. A second such face is excluded by separation. This geometric test designates the initial detection without an identity label. A face centred at $c$ with $2\varepsilon+a<d/2$ always passes it.

For a rigid face the four velocities at the trigger are $u_j=U+\omega a J e_j$, where $U$ is the material velocity at $c$ and $J$ is a quarter turn. As in the [four-view motion experiment](circulation.md#2-four-views-of-a-single-motion), take $s_j$ to be the sign of $u_j\cdot u_{j+1}$ cyclically. Require nonzero products and accurate sign sensing. Assume a physical transducer sampling those very sites at the first trigger. It sends a complete canonical C pulse to the corresponding sign source on each device. All sources receive A and B. At exact rest the central auxiliaries therefore satisfy

$$
\dot m_{C,j,s}(0^+)=(\ln4)M_{C,j,s}\,\mathbf 1\{s=s_j\}.
$$

The guard on $z_0$ and the velocity sampling must refer to the same event. A report of an earlier position or a separately supplied word would not establish this connection. The ideal right derivative describes the cell's initial direction. Measuring the incident motion with a real instrument would require its own timing and error bounds.

Use the protected write, homologous rows and acceptance test of [first-origin, Section 4](first-origin.md#4-writing-and-consuming-the-relation) with $S=0$. After preparation either device can change hands. The live test still requires both original devices, complete deliveries and direct monitoring at the specified ports. Accepting their matching row certifies the four signs and spends the physical reading. It supplies **no information about who carries the reader**.

### Through delivery

Track the initial detection by the rule in Section 2 in every gap from the trigger through a frame taken after the reciprocal verdict. Include preparation and any waiting time. Refuse on loss of required coverage, a failed bound or a tie. A verifier must have independent grounds for the physical bounds. The measured coordinates alone cannot certify that no body went unseen.

Only after an accepted reading, target a local effect at the final tracked point $z$. Suppose the effect has radius $b$, aiming error at most $\eta$ and time from the last frame through completion at most $\tau$. Require

$$
\varepsilon+\eta+b+v\tau<d/2.
$$

Every point of the effect remains inside the tracked face by the triangle inequality. Another face cannot receive it. Assume direct, unobstructed delivery with no redirection, triggered only once by the live verdict. Alternatively, for a fixed delivery site $p$, add $\|p-z\|$ to the left side and authorize the occupant only when the stronger inequality holds.

**Local service theorem.** Under these conditions and the strict sampling bound below, a clean first test with the original pair serves the original face. Every effective service goes to that face, even with the extra post-preparation pulses permitted in the reciprocal proof. Indeed, the initial guard identifies the physical source of the four signs. Uniqueness in each frame gap carries its detection forward by induction. The last inequality covers the whole delivery. The [six simultaneous MARKs](paired-read.md#4-why-even-extra-pulses-cannot-separate-the-two-changes) spend the eligible pair, so a second distinct accepted firing pair is impossible. A record of a verdict never triggers the actuator. Obstruction or withholding the devices can prevent service.

## 2. A sharp bound for tracking with no names

For a gap of duration $T$ put $V=vT$. For $2\le k\le n$ define

$$
\theta_k=\pi/k,\qquad s_k=\sin\theta_k,\qquad R_k=\frac{d}{2s_k}.
$$

In the range $\varepsilon<R_n\sin(\theta_n/2)$ put

$$
\alpha_k=\arcsin(\varepsilon/R_k),\qquad
\beta_k=\theta_k-2\alpha_k,\qquad B_k=R_k\beta_k .
$$

**Theorem.** For two frames of anonymous positions in dimension at least two, the correspondence is uniquely recoverable on every admissible motion exactly in the range

$$
\boxed{\quad \varepsilon<\frac{d}{4\cos(\pi/(2n))},\qquad
 vT<\frac{d}{2\sin(\pi/n)}
 \left[\frac{\pi}{n}-2\arcsin\!\left(\frac{2\varepsilon\sin(\pi/n)}{d}\right)\right].\quad}
$$

The two bounds mean $\varepsilon<R_n\sin(\theta_n/2)$ and $V<B_n$. The threshold concerns the two sets of positions alone. It does not assert uniqueness of the paths between frames. Extra physical observations can provide further information.

**Decoder.** For the reported positions $A_i$ and $B_j^{\mathrm{obs}}$ choose the bijection $\sigma$ minimizing

$$
\sum_i \|A_i-B_{\sigma(i)}^{\mathrm{obs}}\|^2 .
$$

Under the bounds this optimum is unique and correct. This is the ordinary linear assignment problem with squared distances as costs. The decoder uses no velocity estimates, private features or intermediate trajectories. With exact positions and two bodies the travel bound is $\pi d/4$. For many bodies with exact positions it tends to $d/2$.

### Why equality already loses the correspondence

Write $R=R_n$, $\theta=\theta_n$, $\alpha=\alpha_n$. Use two possible motions of a regular $n$-gon of circumradius $R$ and side $d$ (two opposite points for $n=2$). In one motion vertex $j$ turns uniformly from $2j\theta+\alpha$ to $2j\theta+\theta-\alpha$. In the other it turns from $2j\theta-\alpha$ to $2j\theta-\theta+\alpha$. Both travel $R(\theta-2\alpha)=B_n$.

Report points of radius $R\cos\alpha$ at angles $2j\theta$ in the first frame and $(2j+1)\theta$ in the second. These are chord midpoints with error $R\sin\alpha=\varepsilon$ in both motions. Detection $j$ goes to $j$ in one history and to $j-1$ modulo $n$ in the other. The same first detection can be designated in both. The reports agree, so no decoder of these frames alone can always decide correctly. If $\varepsilon\ge R\sin(\theta/2)$, use $\alpha=\theta/2$ in this construction. Stationary bodies already suffice.

### Why the longest cycle controls the bound

Put $p=2\varepsilon/d$. The first bound implies $p<1/(2\cos(\theta_n/2))\le1/\sqrt 2$. For $s=\sin(\pi/k)$,

$$
\frac{2B_k}{d}=\frac{\arcsin s-2\arcsin(ps)}{s}.
$$

The coefficient of each $s^{2j}$ for $j\ge1$ is a positive multiple of $1-2p^{2j+1}>0$ by the arcsine series. The expression increases in $s$, including at 1 by continuity. Thus $B_k\ge B_n>0$. It suffices to prove a positive cost increase separately for each nontrivial cycle of a competing assignment.

## 3. Cost of a wrong cycle

Consider a cycle of length $k$. Index its bodies in cycle order for the proof, with the true assignment written as the identity. Suppress the subscript $k$ on $\theta,s,R,\alpha,\beta$. Let $P$ shift the $k$ entries by one. Write $A,B$ for the two reported arrays in true order. Use the sum of squared Euclidean norms for the squared norm of an array. Reparametrize the true paths as $X$ on $[0,\beta]$, so each speed is at most $V/\beta$ almost everywhere. Define

$$
D=\|A-PB\|^2-\|A-B\|^2,\qquad
E=\|A-X(0)\|^2+\|B-X(\beta)\|^2 .
$$

We claim the following quantitative bound.

$$
\boxed{D\ \ge\ \frac{2ks\cos^2\alpha}{\beta}
\left[(R\beta)^2-V^2\right].}
$$

For now take $\varepsilon>0$. Put $t=\tan\alpha$, $\lambda=1/(\sin\alpha\cos\alpha)$ and $Q=I-P$. The estimate we need is

$$
\int_0^\beta\|X'\|^2\,du+\lambda E+\frac{D}{2s\cos^2\alpha}
\ \ge\
\frac{\displaystyle\int_0^\beta\|QX\|^2\,du+
 t\left(\|QX(0)\|^2+\|QX(\beta)\|^2\right)}{4s^2}.
\tag{1}
$$

Indeed $\|QX\|^2\ge kd^2$ everywhere, $E\le2k\varepsilon^2$ and $\lambda\varepsilon^2=tR^2$. The endpoint terms cancel in the bound, leaving

$$
\frac{kV^2}{\beta}+\frac{D}{2s\cos^2\alpha}\ \ge\ kR^2\beta .
$$

This proves the claim once (1) is established. For exact observations use arbitrarily small positive error bounds and pass to the limit. Every wrong permutation decomposes into disjoint cycles. If $V<B_n$, each nontrivial cycle strictly raises the total cost. Even a further error of at most $\delta$ in each individual squared cost preserves the result when

$$
\delta<\min_{2\le k\le n}\frac{s_k\cos^2\alpha_k}{\beta_k}(B_k^2-V^2),
$$

since at most $2k$ signed entries enter a cycle difference.

## 4. Proof of the weighted estimate

Apply the unitary discrete Fourier transform in the cycle index, separately in each spatial coordinate. The constant mode is immediate because $Q$ and the cost difference vanish there. For any other mode $m=1,\ldots,k-1$ choose the convention with $P$ acting by $e^{2im\theta}$. Define

$$
q=\frac{\sin(m\theta)}s,\qquad
G=\frac{1-e^{2im\theta}}{2qs},\qquad
y=qt,\quad C=\frac{1+t^2}{1-y^2},\quad h=q\beta .
$$

Then $|G|=1$, $\operatorname{Re}G=qs$ and $1\le q\le 1/s$. Also $y<\tan(\theta/2)/s=1/(1+\cos\theta)\le1$ and $0<h\le\theta/s\le\pi/2$. In this mode $\|QX\|^2/(4s^2)$ contributes $q^2|f|^2$ for the complex path $f$. Write $u=f(0)$ and $w=f(\beta)$.

**Minimize over the two observations.** Let $Z$ be their column of two Fourier coefficients and $F=(u,w)^\top$. The contribution of $\lambda E+D/(2s\cos^2\alpha)$ is

$$
\lambda\left(Z^*
\begin{pmatrix}1&yG\\y\overline G&1\end{pmatrix}
Z-2\operatorname{Re}(Z^*F)+F^*F\right).
$$

The matrix is positive definite with determinant $1-y^2$. Completing the square gives the lower bound

$$
-q^2tC(|u|^2+|w|^2)+2qC\operatorname{Re}(\overline u G w).
\tag{2}
$$

**Minimize over the path with these endpoints.** The function

$$
f_*(x)=\frac{u\sin(q(\beta-x))+w\sin(qx)}{\sin h}
$$

has the required endpoints and satisfies $f_*''=-q^2 f_*$. Subtract it from $f$. The cross term vanishes by integration by parts. The zero-endpoint remainder contributes a nonnegative amount by $\int|g'|^2\ge(\pi/\beta)^2\int|g|^2$ (expand in the sine basis) and $q\beta\le\pi/2$. Evaluating the boundary term gives

$$
\int_0^\beta (|f'|^2-q^2|f|^2)\,dx
\ \ge\ q\cot h\,(|u|^2+|w|^2)
      -2q\csc h\,\operatorname{Re}(\overline u w).
\tag{3}
$$

**Check the remaining two-by-two form.** Add (2) and (3), subtract the right-hand endpoint term $tq^2(|u|^2+|w|^2)$ of (1) from the sum, and scale by $\sin h/q$. The required condition on the diagonal and off-diagonal entries is

$$
L=\cos h-y(1+C)\sin h\ \ge\ |1-C\sin h\,G| .
$$

For $q=1$ the two sides equal $\cos\theta/\cos(2\alpha)\ge0$. In general, direct expansion gives

$$
\frac{L^2-|1-C\sin h\,G|^2}{2C\sin h}
=qs-y(1+1/C)\cos h-J\sin h ,
$$

$$
J=\tfrac12\left(\frac{(1-y^2)^2}{1+t^2}+1+t^2-2y^2\right).
$$

As a function of $y^2\in[t^2,1)$, $J$ decreases from $\cos(2\alpha)$. Also $y(1+1/C)\le q\sin(2\alpha)$ since $y\ge t$. Now $\cos h\le\cos\beta$, $\sin h\le q\sin\beta$ and $\cos(2\alpha)>0$. The displayed difference after division is at least

$$
q\,[s-\sin(2\alpha)\cos\beta-\cos(2\alpha)\sin\beta]=0.
$$

For $q>1$ the sine bound is strict because $\sin x/x$ strictly decreases on $(0,\pi/2]$. Thus $L$ cannot vanish there. For fixed $k,m$ with $q>1$, vary $\alpha$ continuously from zero to its chosen value. At zero $L=\cos(q\theta)>0$, since then $k>2$ and $\theta/\sin\theta<\pi/2$. Hence $L$ stays positive. This finishes the mode estimate without losing the sign when squaring. Summing by Parseval proves (1).

## 5. Reproducible exchange and boundary cases

The [script](witness_path.py) uses a square of side 2 with initial centres $(1,1),(-1,1),(-1,-1),(1,-1)$ in that order. The contact is at $(1,1)$. Each of three gaps lasts one unit. Rotate the configuration twice by $\phi=2\arctan(7/17)$, then by $\pi/2-2\phi$. Each turn is uniform and $\cos\phi=120/169$, $\sin\phi=119/169$. All four bodies reach their neighbours' starting points.

At the first instant the contact face has centre velocity $\phi(-1,1)$ and spin $6\phi$. With $a=1/4$ and $J$ counterclockwise, the four adjacent velocity products in units of $(\phi/2)^2$ are $20,8,-4,8$. They select the word $(+,+,-,+)$. Keep the bodies at their new locations after the three turns. Hand both devices to the occupant of $(1,1)$ after preparation ends at time 162. Begin the reciprocal test at 163. In the extended example the station receives a frame every unit through time 171, after the guard ends at 170.601. The effect finishes by 171.18 on the face now at $(-1,1)$.

| Quantity | Example |
| --- | --- |
| Centre separation $d$ | 2 |
| Error bound $\varepsilon$ | 0.002 |
| Travel budget per gap $V$ | 1.106 |
| Certified threshold $B_4$ | Between 1.106720 and 1.106721 |
| Displacement-compatible permutations at the first gap, even with exact centres | 2 |
| Minimum squared cost assignments | 1 |
| Final aiming error, effect radius, travel during delivery | 0.02, 0.10, 0.20 |

The detector order changes during the exchange. The script runs 256 coordinated error patterns, checks all 768 assignments against exhaustive enumeration and verifies the motion bounds with rational estimates. It extends one run through the final guard with the handoff stipulated. The R timing and consumption checks are in the separate first-origin script. For a separate exact boundary example, take $n=2$, $d=2$, $\varepsilon=3/5$. The first reports are $\pm(4/5,0)$ and the last are $\pm(0,4/5)$. The designated centre can go from $(4/5,\pm3/5)$ to $(3/5,\pm4/5)$ along a unit circle. Its destination changes with the sign while the reports stay fixed. The decoder refuses the tie.

~~~sh
python3 -I -B witness_path.py > actual-witness-path.txt
diff -u witness-path-results.txt actual-witness-path.txt
python3 -I -B first_origin.py > actual-first-origin.txt
diff -u first-origin-results.txt actual-first-origin.txt
~~~

Python 3.10+ and the standard library suffice. The example uses exact subset enumeration for the assignment. A floating-point check of the mode algebra is separate from the proof. Neither the script nor the existing Lean modules certify a physical tracking instrument.

## 6. What remains transferable?

**Continuity of the body.** The verified property is continuity from the material face producing the first four velocities to the face receiving a local effect. No body carries a required device between those dates. The proof uses physical separation, a speed bound, complete public observations and protected local delivery. It works even when the spatial order changes. It does not derive these observations from the internal state of R.

**A person giving an order.** Fix the entire accepted experiment, including the trajectories of all bodies and the motion of the hardware. In one history the original witness authorizes the operation. In another a second person gives the order while the original witness cooperates in exactly the same physical actions. If both assignments of control are allowed, every position, current and observed result agrees. Even an adaptive verifier with the same random tape takes identical decisions, by induction on its observations. Requiring personal acceptance in one history and rejection in the other contradicts this equality. This applies the [control criterion](beneficiary.md#4-application-to-the-first-witness) to the enlarged observation set.

**A key or other classical result.** If the delivered service consists of a freely copyable value, its recipient can share it after the only authorized action. This is the [receipt obstruction](receipt.md). The path theorem establishes neither key confidentiality before use nor exclusive knowledge after use. The single-use statement comes from the R reading. If handing over the equipment also removes the verifier's independent physical observation or control of delivery, the path theorem no longer applies.

### Related work

[Kuhn (1955)](https://doi.org/10.1002/nav.3800020109) treats the assignment problem. [Chertkov et al.](https://arxiv.org/abs/0909.4256) study inference from successive particle images with probabilistic motion models. [Pech (1990), Theorems 1 and 2](https://dml.cz/handle/10338.dmlcz/118412) develops polygon and curve chord inequalities using Fourier analysis. The estimates above give a self-contained argument for the bounded-error observation model. No claim of historical priority is made.
