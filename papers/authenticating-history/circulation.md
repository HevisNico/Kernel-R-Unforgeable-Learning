# Can a first contact survive an exchange of places?

[Checks](circulation.py) · [Expected output](circulation-results.txt) · [Earlier channel experiment](same-disk.md) · [Equal access, page 7](read-once.tex#L267-L285)

Two identical disks visit a station in a circular tank. The station records four directions of the first motion, then stops observing the disks. The disks can trade places, share every record and coordinate their movements. On return, eight point measurements in the fluid and four cell votes suffice to act once on the disk that made the first contact.

![D receives the write at the origin. After a half-turn exchange, the eight probes surround E at the same station.](circulation.svg)

**Conditional result.** The spatial order of the disks can reverse. What persists is a circulation around each moving boundary. Both circulations start at zero. The first four gain changes in Kernel R drive a specified force over a region of radius three disk radii. Stopping the force there creates vorticity in the fluid. The proof bounds its effect on the eight measurements even after a long, unobserved motion.

| Quantity at a regular test with the correct word | Certified value |
| --- | ---: |
| Signed reading for the original disk | Above 0.534 |
| Signed reading for the other disk | Below 0.354 |
| Decision threshold | 0.5 |
| Absolute error in estimating either circulation | Below 0.354 |

The sensors, force and local actuator are additions to the cell model. The word can be public. The result identifies a material body. The last section explains why a change of human operator remains unobservable.

## 1. Experiment and guarantee

Take two closed unit disks in a circular tank of radius 16 centred at the origin. Prescribe twice continuously differentiable motions without collisions, replacements or contact with the wall. Use no other forcing except gradients of single-valued potentials, which can be absorbed into the pressure. The two-dimensional fluid has unit density, is incompressible and inviscid, and slips at the boundaries. Its normal velocity agrees with each boundary. Initially it is irrotational, with zero circulation around each disk and compatible normal velocities. We work on intervals with regular Euler flow, allowing piecewise regular forcing in time. No assumption of fluid rest is needed at first contact.

* **At acquisition** the centre of one disk is within $1/8$ of the origin. Its translation speed is at most $1/4$ until time 1.255. Thus this same disk covers the core of radius $1/2$ throughout the write, since $1/8+1.255/4<1/2$. Call it D in the proof. The station receives no label. The other disk need only respect noncollision.
* **Between visits** neither the ordering nor the paths, speeds or elapsed time have to be recorded. For instance, starting at $(0,0)$ and $(8,0)$, take centres $(4,0)\pm4(\cos\theta,\sin\theta)$ from $\theta=0$ to $\pi$. The gap between centres stays 8. The final anonymous positions equal the initial ones.
* **At the decision** the candidate is centred at the origin. The centres are more than 4 apart and each is more than 3 from the wall. Both translation speeds are at most 1. The station samples the fluid directly and acts locally on the disk at the origin. A delay below 1 is also safe if that disk's speed stays at most 1 until the action, since it still covers the origin. A report cannot trigger an action.

In the regular experiment the first disk succeeds with the original word on its first test after a quiet wait of at least 20 time units. Every effective action requires that disk and that word, and there is at most one action. The exclusion and one-use claims allow extra admissible native pulses after acquisition, with intact sensors, compulsory test pulses and the specified physical couplings. Such pulses can cause a refusal. Arbitrary forces on the fluid or replacement of measurements are outside the planar theorem.

## 2. Four views of a single motion

Use cyclic points $e_j=(1,0),(0,1),(-1,0),(0,-1)$ relative to the centre of D. Let $J$ rotate by $+\pi/2$. For translation V and spin $\Omega$ at contact, the four material velocities are $v_j=V+\Omega Je_j$. Each edge supplies one sign

$$
x_j=\operatorname{sgn}(v_j\cdot v_{j+1}),\qquad
X=(x_1,x_2,x_3,x_4),\qquad P(X)=\prod_j x_j .
$$

Read indices cyclically. Require nonzero products with measurement errors smaller than their magnitudes. The transducer sends one canonical pulse to port A for $+1$ and B for $-1$ on a separate rested cell for each edge at time zero. These are the only acquisition pulses through time 1.255. The initial auxiliary derivative points along the actual port. We use a fixed wiring convention for the full word. Reversing the representative of one velocity axis flips both incident signs and preserves P, as in [the four-view construction](first.tex#L15-L42).

| $100V$ | $100\Omega$ | Products multiplied by 10,000 | P |
| --- | ---: | --- | ---: |
| (3, 1) | 1 | 8, 6, 12, 14 | +1 |
| (3, 1) | 3 | 4, −2, 16, 22 | −1 |
| (3, 0) | 4 | −3, −3, 21, 21 | +1 |

Opposite products sum to $2|V|^2$. At most one of each opposite pair can be negative. The examples and their quarter turns realize all nine possible patterns in the oriented convention. The checks also cover all sixteen abstract words. No uniformity or entropy claim follows from either count. Many motions have the same word.

## 3. A write window that cannot reopen under native inputs

Use the [cell equations](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/model/CELL.md) and [the parameter box and timing bounds](same-disk.md#2-how-the-first-pulse-selects-a-cell) with nominal rest, thresholds and initial gains, energy 100 and independent fixed offsets up to 0.3% on sensor gains, drain rates and caps. We omit the common A and C volley of the channel experiment.

The single outer pulse stays silent. Its full exposed ERROR raises the selected log-gain by $d=8(0.1-0.025)=0.6$. With $L=0.3$, use the actual log-gains of cell j to form

$$
s_j=\frac{z_{j,A}+z_{j,B}-2\ln L}{d},\quad
D_j=\frac{z_{j,A}-z_{j,B}}d,\quad S=\sum_j s_j .
$$

During acquisition $0\le s_j\le1$, $D_j=x_js_j$ and S rises continuously from 0 to 4. Later native inputs can only increase S or leave it unchanged. An external transducer draws on the actual rate of gain change. Its force coefficient is

$$
w(t)=\frac83(1+\rho(t))\,\mathbf 1_{\{7/2<\widetilde S<31/8\}}\,
      \left(\prod_j\operatorname{sgn}\widetilde D_j\right)\dot S(t).
$$

Allow $|\widetilde S-S|\le1/64$, $|\widetilde D_j-D_j|\le1/4$ and $|\rho|\le1/32$. This specifies a relative error on the rate signal, with no additive current when the gate is off.

When the gate can be on, $223/64<S<249/64$. Each of the other three cells has contributed at most one dose, so every $s_j>31/64$. The four measured signs are already correct. Once $S\ge4$ even the smallest allowed reading exceeds the gate. Integrating against $dS$ gives, with $\gamma=\int w(t)\,dt$,

$$
\frac{341}{384}=\frac{31}{32}\frac{11}{12}
\ \le\ P(X)\gamma\ \le\
\frac{33}{32}\frac{13}{12}=\frac{143}{128}<\frac98 .
$$

Indeed the guaranteed and possible intervals differ from the nominal width $3/8$ by $2/64$ in either direction. A noisy comparator need not switch just once. The integrated dose and the permanent closure are what matter.

**Timing.** If the ERROR starts at $T_j$ and its rate is $\lambda_j$, the progress is $(4/3)(1-e^{-\lambda_j(t-T_j)})$ clipped to $[0,1]$. The start lies between $0.019+1.08/1.003$ and $0.021+1.08/0.997$. The rate is within 0.3% of $\ln(4)/0.15$. At 1.210 even the fastest progress is below $223/256$. At 1.247 even the slowest exceeds $249/256$. The force can act only inside that short interval. Acquisition remains protected through 1.255.

## 4. Local forcing and the two boundary circulations

Write $H_c(x)=J(x-c)/(2\pi |x-c|^2)$. During the write the core lies inside D. In the fluid use the spatial field

$$
A(x)=f(|x|^2)H_0(x),\qquad
f(v)=1-\int_0^{(v-9/4)/(27/4)} b(t)\,dt .
$$

Here $b(t)=(153/128)(1-(2t-1)^8)^2$ on $[0,1]$ and zero elsewhere. Its integral is one. Hence f equals one up to radius $3/2$ and zero from radius 3 out. Regularize inside the covered core by multiplying by $1-(1-4|x|^2)^4$ there and taking the limit at zero. This removes any singularity when the disk subsequently moves away.

For velocity u, pressure p and counterclockwise circulation $\Gamma_i$ around the boundary of disk i, use

$$
\partial_tu+(u\cdot\nabla)u=-\nabla p+wA,\qquad
\nabla\cdot u=0,\qquad
\Gamma_i=\oint_{\partial B_i(t)}u\cdot d\ell .
$$

Slip changes the parametrization of the boundary. Impermeability carries it to the same moving boundary. Differentiating the material loop integral adds the integral of a gradient from the moving line element. This and the pressure gradient integrate to zero, leaving

$$
\dot\Gamma_i=w\oint_{\partial B_i(t)}A\cdot d\ell .
$$

For the unforced conservation law see [Glass, Lacave, Munnier and Sueur, p. 2](https://arxiv.org/pdf/1902.07082#page=2). The forcing and readout estimates here are additional to that law.

Throughout the write, D encloses the core and its entire rim lies inside radius $3/2$. The period of A there is one. Away from the core the scalar curl of A is $f'(|x|^2)/\pi\le0$. The other disk misses the core, so its period is nonpositive by Stokes, even if it enters the taper. After the write both circulations are constant. For the other disk E,

$$
\Gamma_D=\gamma,\qquad -1/5\le P(X)\Gamma_E\le0 .
$$

To see the numerical bound, the peak of $|f'|$ is $(153/128)/(27/4)$, the area of E is $\pi$ and $\int |w|=|\gamma|<9/8$. The same product of peak and dose is below $1/5$.

**Vorticity left in the fluid.** Set $\zeta=\operatorname{curl}u$. Along a fluid trajectory its derivative is $w\operatorname{curl}A$. The core is covered whenever $w\ne0$, and the integral of the absolute curl over the whole taper is one. Area preservation and the peak bound give, at every later read,

$$
\|\zeta\|_\infty\le B=\frac1{5\pi},\qquad
\|\zeta\|_1\le9/8 .
$$

This handles transport of the vorticity to the vicinity of either disk. Assuming that all of it stays near the station would leave a gap in the argument.

**An exact write.** For a concrete motion take the first centre at $t(1-t)^3V$ on $[0,1]$ and the other at $(8,0)$. Hold both centres still thereafter through the write. The initial spins in the examples are compatible with slip. Before forcing, a harmonic potential with the prescribed normal velocities and zero periods gives the flow. It exists by the compatible Neumann problem, and the time and convective derivatives are gradients. Once translation stops the fluid is at rest. In polar coordinates put $a(s)=f(s^2)/(2\pi s)$ for $s\ge1$ and $g(t)=\int_0^t w$. In the fluid an exact solution from then until the disks move again is

$$
u=g(t)a(s)e_\theta,\qquad p=g(t)^2\int_3^s a(v)^2\,dv/v .
$$

The radial pressure gradient balances the centripetal acceleration. The tangential acceleration is exactly the applied force. Both fields vanish past radius 3. This realizes a clean write and return at rest. The estimates for moving returns apply on every regular interval of the prescribed flow.

## 5. Eight point readings despite the transported vorticity

Measure the tangential fluid velocity at $N=8$ equally spaced directions on a circle of radius $r=9/8$ about the candidate. A common angular offset is immaterial. The sensors are simultaneous and nonperturbing, with exact positions and absolute speed error at most 0.01 apiece. Let $\widehat\Gamma$ be $2\pi r$ times their mean. The annulus $1<s<R=3$ about the candidate lies in the fluid.

| Contribution to the absolute circulation error | Upper bound |
| --- | ---: |
| Vorticity between the rim and the probe circle | $17/320$ |
| Harmonic modes surviving the angular average | 0.050 |
| Forced modes surviving the angular average | 0.179 |
| Measurement error | 0.071 |

The first bound is $\pi B(r^2-1)$ by Stokes. The last is $2\pi r/100$. We derive the two middle bounds next.

### 5.1 A speed bound independent of the intervening paths

At a read the fluid velocity satisfies $\|u\|_2<11$, using area measure. Extend the vorticity by zero to the plane. The field $K=H_0*\zeta$ has the required curl and zero periods around the two disks, since the extension vanishes inside them. Only kernel distances at most 32 occur in the tank. The truncated kernel has $L^1$ norm 32, so Young's inequality gives

$$
\|K\|_2\le32\|\zeta\|_2\le32\sqrt{9/(40\pi)} .
$$

Subtracting K and the two fields $\Gamma_i H_{c_i}$ centred on the disks leaves a curl-free field with zero periods, hence a single-valued gradient. The orthogonal projection of u onto divergence-free fields tangent to every boundary therefore has norm at most

$$
32\sqrt{9/(40\pi)}+(9/8+1/5)\sqrt{\ln(32)/(2\pi)} .
$$

Here each $H_{c_i}$ is integrated only from distance 1 to at most 32. The orthogonal remainder is a harmonic gradient imposing the boundary normal velocities. By integration by parts it minimizes the squared norm among divergence-free fields with those normals.

For a disk translating at V take the trial field $J\nabla\psi$ on its collar $1<s<2$, with $z=x-c_i$, $s=|z|$ and

$$
\psi=(-JV\cdot z)(4/s^2-1)/3 .
$$

Set it to zero outside the collar. Its inner normal component agrees with the translation, and the outer normal component vanishes. The continuous stream function gives a weakly divergence-free extension. Its squared norm is

$$
\frac{\pi |V|^2}{9}\int_1^2 [(4/s^2+1)^2+(4/s^2-1)^2]s\,ds
=\frac{5\pi}{3}|V|^2 .
$$

The two collars are disjoint. Adding $10\pi/3$ to the square of the projection bound gives less than 121.

### 5.2 Harmonic part of the angular error

The annulus has zero net radial flux, so $u=J\nabla\psi$ there with a single-valued stream function and $\Delta\psi=\zeta$. Split it into the harmonic extension of its boundary values and a remainder with zero Dirichlet data. Their gradients are orthogonal. The inner boundary data have only a constant and a translation mode of order one. The equally spaced average retains the mean and orders $n=N,2N,\ldots$ only. For each such order the harmonic extension has the form

$$
(s^n-s^{-n})(a_n\cos n\theta+b_n\sin n\theta).
$$

Its gradient has squared norm $\pi n(R^{2n}-R^{-2n})(a_n^2+b_n^2)$. The total over retained modes is at most $U^2$, where $U=11$. At the probe circle the quantity being averaged is $2\pi r\partial_r\psi$. Cauchy–Schwarz and $r^n+r^{-n}\le r^n(1+r^{-2N})$ bound its harmonic error by

$$
2\sqrt\pi\,U(1+r^{-2N})
\sqrt{\frac{N q}{(1-q)^2(1-R^{-4N})}}<0.050,\qquad
q=(r/R)^{2N}.
$$

The geometric factor uses $\sum_{k\ge1} kq^k=q/(1-q)^2$.

### 5.3 Vorticity part of the angular error

For order $n\ge1$ the radial Green function of the negative Laplacian with zero Dirichlet data, integrated against $s\,ds$, is

$$
G_n(r,s)=
\frac{(l^n-l^{-n})(h^{-n}-R^{-2n} h^n)}
{2n(1-R^{-2n})},\qquad l=\min(r,s),\quad h=\max(r,s).
$$

The two factors solve the homogeneous radial equation and vanish on the respective endpoints. The jump of $r\partial_rG_n$ as r increases through s is $-1$. The remainder uses source $-\zeta$. Differentiation for $n=kN$, $k\ge1$, gives the following bounds off the diagonal.

$$
|r\partial_r G_n(r,s)|\le
\begin{cases}
(1+q)(s/r)^n/2 & s<r,\\
(1+r^{-2N})(r/s)^n/2 & s>r .
\end{cases}
$$

The discarded factors are $(1-s^{-2n})/(1-R^{-2n})$ and $(1-(s/R)^{2n})/(1-R^{-2n})$, respectively. Both lie in $[0,1]$.

At each radius s the sum of squares of the real sine and cosine coefficients of vorticity is at most $2B^2$ by Parseval. Apply Cauchy–Schwarz at fixed s over the retained orders. For $x=\min(s/r,r/s)$ the geometric square root is $x^N/\sqrt{1-x^{2N}}$. On the inner interval its integral against $s\,ds$ is at most $\pi r^2/(2N)$ by substituting $y=(s/r)^N$. On the outer interval use $y=(r/s)^{N-2}$ and $1-(r/s)^{2N}\ge1-y^2$ to obtain at most $\pi r^2/(2(N-2))$. This integrable bound also justifies summation at the probe circle. The vorticity contribution is thus at most

$$
2\pi\sqrt2\,B\,\frac{\pi r^2}4
\left(\frac{1+q}{N}+\frac{1+r^{-2N}}{N-2}\right)<0.179 .
$$

Summing the four errors gives $|\widehat\Gamma-\Gamma_i|<0.354$. No independence between probe errors or mixing assumption on the fluid is used.

**Comparison with a force reaching the wall.** Taking $f=1$ throughout the fluid eliminates the taper, so $\zeta=0$ and $\Gamma_E=0$. The same projection estimate gives $U^2\le10\pi/3+(9/8)^2\ln(32)/(2\pi)<12$. The harmonic error is below 0.016 and the total below 0.087. The larger bound above pays for keeping the applied force local.

## 6. The four cell votes and the local decision

The force records just the loop sign. Two different words can have the same sign. The [single exposed cell test and guard argument](same-disk.md#3-reading-one-pair) resolve the full word. At the end of our shorter acquisition each cell has gains $U_0=0.3e^{0.6}$ on its first port, L on the opposite port and $C=1.2$ centrally. These are precisely the exposed cell's gain values used in that test. The idle residue by time 20 is below 0.0005.

At each test, for every proposed sign $y_j$ in Y, impose three full pulses on its cell. Send C at local time 0, the outer port opposite to the proposal at a time in $[0,0.05]$ and C again in $[1.26,1.27]$. Test starts are at least 16 apart. Use the earliest directly observed FIRE whose measured time is at least $-13.1$. Its measured time must be strictly between 1.30 and 1.39. Timestamps have absolute error at most 0.01 and all relevant records arrive by local time 1.5. Silence gives no vote.

* **Clean first test.** A match gives a true FIRE in $(1.32,1.35)$. A mismatch gives one in $(0.70,0.85)$. The timing enclosures use only the gains and residual bound above.
* **A yes vote implies a match.** It excludes any actual FIRE from $-13$ through 1.26. Earlier protection has ended before $-0.5$. With a wrong proposal the initial C and reinforced outer port already force a FIRE before 0.85. Additional native pulses only add nonnegative current and the gains cannot decrease.
* **A yes vote consumes that vote.** A central cycle running at zero or started by the compulsory C pulse ends before 1.255. Its ERROR lasts less than 0.151. The guard forces full exposure even if ERROR began just before zero. The central gain therefore reaches at least $1.2e^{0.6}$. At any later test the first C forces a FIRE before 0.46 or the guard fails.

At local time 1.5 require all four votes and

$$
P(Y)\widehat\Gamma>1/2 .
$$

Positive votes imply $Y=X$. For D the signed measurement exceeds $341/384-0.354>0.534$. For E the true signed circulation is nonpositive, so the signed measurement is below 0.354. The conjunction proves exclusion under the stated inputs and gives the clean first success. A second action would require four more positive votes, contradicting consumption. The fluid trace itself can persist after the vote is spent.

## 7. A separate three-dimensional construction

A closed surface has zero total signed flux of a curl. This rules out simply summing the normal vorticity over a body. Instead measure its total variation on the fluid side of the moving surface,

$$
M_i(t)=\int_{\Sigma_i(t)} |(\nabla\times u)\cdot n|\,dS .
$$

The next construction needs direct access to an entire surface at the read and a bound on its deformation. The eight-point planar estimate does not carry over. We assume a regular, incompressible slip flow for the interval considered. Global regularity in three dimensions is outside the result.

### 7.1 An exact local write without a bound on angular drift

Use a finite collection of disjoint smooth closed bodies. At contact, a flat face in the plane $z=0$ supplies the in-plane velocities at the four views of Section 2. Require the closed unit patch at the station to stay covered by the candidate surfaces from first contact through 1.255. This condition can be checked without an identity label. The patch times the time interval is connected, and its intersections with the moving surfaces in space-time are finitely many disjoint closed sets covering it. Exactly one is nonempty. The material points within that face can change.

A fixed parallel wall at $z=d_0>0$ forms a fluid gap above this patch. No other candidate touches the gap. Hold the bodies stationary from 1.210 to 1.255 and take the fluid at rest at 1.210. For example, before the gate opens one may stop an initially moving body in unforced irrotational flow with all periods zero and impermeable walls. At rest the compatible harmonic gradient vanishes. The wall is part of the apparatus and is excluded from the candidates.

Define $H(t)=2772\int_0^t v^5(1-v)^5\,dv$ for $0\le t\le1$. Use the radial profile

$$
F(y)=
\begin{cases}
H(9y) & 0\le y<1/9,\\
1 & 1/9\le y\le4/9,\\
H((9-9y)/5) & 4/9<y\le1,\\
0 & y>1 .
\end{cases}
$$

With horizontal radius s set $a(s)=F(s^2)/(4\pi s)$, taking zero on the axis. In the gap apply the force $W(t)a(s)e_\theta$ up to radius 1, with zero force elsewhere. Here

$$
W(t)=\frac{3+\widetilde P(t)}2 |w(t)|,\qquad
\widetilde P(t)=\prod_j\operatorname{sgn}\widetilde D_j(t),\qquad
G(t)=\int_{1.210}^t W(v)\,dv .
$$

When the force is active the sign is correct. With $c=(3+P(X))/2\in\{1,2\}$, the final G lies in $[341c/384,143c/128]$. The following fields give an explicit solution during the write inside the gap for $s\le1$, extended by zero elsewhere in the fluid.

$$
u=G(t)a(s)e_\theta,\qquad p=G(t)^2\int_1^s a(v)^2\,dv/v .
$$

The velocity is divergence-free and tangent to both faces. Its convective acceleration is $-G^2a^2 e_s/s$, balanced by the pressure gradient. Only the prescribed force is needed for the time derivative. The profile vanishes to high order at the axis and outer edge. There is no radial drift. The fixed wall acquires a trace as well.

At cutoff the circulation around a centred circle of radius s on the face is $GF(s^2)/2$. The inner rising ramp contributes signed flux $G/2$ and the falling ramp $-G/2$, up to overall orientation. Each ramp has a single sign. Thus $M_D=G$ and all other candidates have $M_i=0$.

### 7.2 Transport, finite panels and an extra force budget

Under subsequent unforced regular Euler evolution, each patch transported by the boundary fluid map preserves its signed vorticity flux by Stokes and the material circulation law. Taking the supremum of sums of absolute fluxes over transported partitions preserves total variation. See [Besse and Frisch, Section 3](https://arxiv.org/pdf/1701.01592#page=15) for the transport of the vorticity two-form.

At cutoff the two signs are separated by an intrinsic distance of at least $1/3$. Suppose a known $\Lambda$ bounds the time integral of $\|\nabla u\|_\infty$ from cutoff to readout. Pulling a surface curve back by the actual flow multiplies its length by at most $e^\Lambda$, by the differential inequality for tangent vectors. No panel of intrinsic diameter below $e^{-\Lambda}/3$ can then contain both transported signs. On any such finite mesh of the current surface, the sum of absolute circulations on the panel boundaries equals the initial mass exactly. The instrument need not track the panels between visits. There is no uniform mesh size for arbitrary deformation.

One can also allow an extra force f **after cutoff**, provided the actual flow remains regular, the same deformation bound holds and for each candidate

$$
\int_{\mathrm{cutoff}}^{\mathrm{read}}\int_{\Sigma_i(t)}
|(\nabla\times f)\cdot n|\,dS\,dt\le3/20 .
$$

Pull each readout panel back along the actual flow. Its initial flux changes by the integrated flux of the curl of f over the moving patch. The sum of the absolute changes is at most $3/20$ by the partition property. The original flux in each pulled-back panel still has a single sign. The reverse triangle inequality therefore bounds the error in the sum of absolute readings by $3/20$ even if the added flux has both signs within a panel.

Allow another $1/8$ in summed absolute instrument errors. Thresholds $1/2$ and $3/2$ distinguish the three classes $0,1,2$, with smallest clearance

$$
2\cdot341/384-3/20-1/8-3/2=1/960 .
$$

Use the four votes as before. Require the class $(3+P(Y))/2$ and apply the action simultaneously to the same body whose surface is measured. This perturbation budget applies to the surface measurement only.

## 8. What the decision certifies

| Question | Result |
| --- | --- |
| Is the word confidential before use? | No secrecy is needed. Every participant may know it. |
| Is an opportunity consumed? | A positive cell vote cannot recur under this test. Some other observations can preserve information. |
| Can a different body receive the action? | Excluded under the stated force, flow, measurement and delivery assumptions. |
| Can someone else control the original body? | The equations allow it. They make no personal identification. |

The circulation cannot be written in the planar example by moving slip boundaries and applying only gradients of single-valued potentials. The material circulation equation would keep both initial zeros. The specified force supplies a nonzero period. The gain equations by themselves supply no such mechanical action.

For personal authentication, fix the entire first event, all subsequent physical trajectories and all inputs. Compare two assignments of control. In one the original witness still controls the returning body. In the other a cooperating witness has transferred control to someone else. No equation or sensor depends on that assignment. Coupling verifier randomness gives identical decisions, even at the first verification, whereas the requested personal guarantee would require opposite decisions. This is the [equal-access obstruction](read-once.tex#L267-L285) applied to control of the recipient. The model would need a further measurable interaction with the actual beneficiary to distinguish those cases.

## Reproduction

From this directory use Python 3.10+ and the standard library with assertions enabled.

~~~sh
python3 -I -B circulation.py > actual-circulation.txt
diff -u circulation-results.txt actual-circulation.txt
~~~

The [script](circulation.py) reuses the cell enclosures from [same_disk.py](same_disk.py). It checks the gate, energy and Fourier bounds with rational arithmetic, the angular patterns, six manufactured radial solutions, the interval endpoints in the decision and six surface reparametrizations. For each manufactured mode it differentiates the solution of the radial equation with constant source $n^2-4$ both directly and by integrating the Green function. The finite cases supplement the proofs. They do not simulate moving Euler flow, validate sensors or verify the argument in Lean. ChatGPT assisted with this note and its checks.
