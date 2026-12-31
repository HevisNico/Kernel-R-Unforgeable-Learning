# Can an object recognize its first four relations on return?

[First-contact square](first.tex) · [Lean source](../../learning-manufacture/lean/FramePrism.lean) · [Finite and rational checks](frame_prism.py) · [Expected output](frame-prism-results.txt)

**Result.** With a measured change of frame at each vertex, the object can decide whether all four relative signs agree across two encounters. The four discrepancies and the first loop parity capture exactly what is independent of the labelling conventions. Three relative bits of frame information suffice and are necessary in the model below. A proposed 35-cell circuit implements the comparison under explicit timing and wiring assumptions.

**Scope.** Agreement identifies a relation. It identifies the actual earlier encounter only when the permitted histories give a unique match. We give an exact condition and a two-encounter counterexample in Section 4. A single successful reading does not identify a human operator.

![The inner square records 0000 and the outer square 1100. With no change of frame, OA and AB disagree. If only A reversed, all four edges agree.](frame-prism.svg)

Both drawings have identical edge words at both dates. Only the measured change at A differs. Both loop parities are zero. The edge order is OA, AB, BC, CO and the vertex order is O, A, B, C throughout.

## 1. What survives a change of convention?

In the [first-contact experiment](first.tex), a canonical input on a rested auxiliary port $i$ gives the initial direction $\dot{\mathbf m}(0^+)=(\ln4)M_i\mathbf e_i$. A binary sign names the active rail. The square uses four relative signs. Flipping the convention at a vertex flips both incident signs. We assume a calibrated measurement with this property at both dates.

Write $x=s^0$ for the original edge word, $y=s^1$ for the return word and $t_u$ for whether the rail named zero at vertex $u$ has changed since enrolment. The two dates and their four connecting edges form a square prism. For a vertex word $a$ put $(\partial a)_{uv}=a_u\oplus a_v$. Define

$$
d_{uv}=s^0_{uv}\oplus t_u\oplus s^1_{uv}\oplus t_v,\qquad
p(x)=\bigoplus_e x_e .
$$

**Theorem 1.** The five bits $(p(x),d)$ form a complete invariant under independent changes of convention at all eight vertices of the prism. The return agrees in every original frame exactly when $d=0000$.

**Proof.** Write $+$ for XOR. Relabellings $a,b$ at the two dates act by

$$
(x,y,t)\longmapsto(x+\partial a,\ y+\partial b,\ t+a+b).
$$

Each endpoint change occurs twice in $d=x+y+\partial t$ and cancels. Each vertex occurs twice in $p(x)$. Transporting the return word into the first frame gives $y+\partial t$, so equality with $x$ is exactly $d=0$.

Conversely, take two records with the same five bits. Their differences $X,Y,Z$ in the three coordinates satisfy $p(X)=0$ and $Y=X+\partial Z$. Start with $a_O=0$ and set $a_A=X_{OA}$, $a_B=a_A+X_{AB}$, $a_C=a_B+X_{BC}$. Even parity closes the last edge. Hence $\partial a=X$. Set $b=a+Z$. Then $\partial b=Y$ and $a+b=Z$, giving the required relabelling. The only other choice complements both vertex words, since a word with zero edge differences is constant on a connected square. This proves completeness.

**A control for the source of the signs.** Suppose $x=k+\partial u$ and $y=\ell+\partial v$, with $u,v$ the orientations of the same four frames in fixed material coordinates. The physical change is $t=u+v$, so $d=k+\ell$. The test compares the two interaction terms after cancelling the frame effects. If the signs come solely from local frame labels, $k=\ell=0$ and every comparison passes. The interaction must contribute something beyond a relabelling for this test to be informative.

The 4,096 binary records form 32 classes of size 128. Exactly 2,048 have $p(x)=p(y)$, but only 256 have $d=0$. These counts describe the full binary input space. No probability law for physical encounters is assumed.

## 2. Why measuring the frame matters

If one can fit $t$ after seeing $x,y$, the test reduces to parity. Indeed $\partial t=x+y$ has no solution for different parities and exactly two complementary solutions for equal parities by the construction above. What matters is that the frame change is determined independently of a choice of alignment. It may be measured at return.

**Theorem 2.** Suppose a fixed summary $Z(t)$ of the transport alone, together with $x,y$, must decide $d=0$ for every input. This is possible exactly when

$$
Z(t)=Z(t')\quad\Longrightarrow\quad\partial t=\partial t'.
$$

**Proof.** If the implication holds, the summary determines the correction. If it fails, choose any $x$ and set $y=x+\partial t$. The two experiments then give the same input to the decision rule but require opposite answers. This applies to nonlinear summaries as well.

There are eight possible corrections, so at least eight summary symbols are needed. Three bits achieve the bound. Store $t_O+t_A,t_A+t_B,t_B+t_C$ and derive the fourth by parity. Three **individual** vertex readings leave two possible corrections. For zero through four individual readings the numbers of possibilities are respectively 8, 8, 4, 2 and 1. This is a fixed-width information bound for an exact all-input comparison, with no compression claim for a restricted physical family.

## 3. A material reference inside R

The object can measure the transport with complementary pairs of cells. No secret value is needed. The two rails at each vertex must follow the same physical channels across dates, and the zero selector must follow the very convention used by the adjacent sign measurements. The two cell outputs retain their original indices. Relabelling the output sockets along with the inputs would lose the comparison.

Use the [reference R equations](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/model/CELL.md), the nominal thresholds and the independent fixed per-port parameter boxes of radius 0.3% in [the recovery proof](recovery.md). Start all cells READY at exact rest with empty lines, gains $(L,C,L)=(0.3,1.2,0.3)$ in outer, central, outer order, $b=0.08$ and energy 100. Copies are canonical. One active raw pulse per port, full deliveries, no reset, no replacement and no settings writes are part of the protocol.

### Eight comparisons across time

Label each pair's cells 0 and 1. For a physical bit $u$ at the first event, pulse outer port $u+i$ on cell $i$ at age zero. Protect this input through age 1.255. The isolated pulse is silent. Its full ERROR raises that port's gain to $U=Le^{0.6}$. At a common return time $T\ge16$, supply the central port and outer port $v$ simultaneously to **both** cells. On a clean return the cell emitting is exactly $i=u+v$.

| Four pairs | First routing $u$ | Return routing $v$ | Emitting index |
| --- | --- | --- | --- |
| Vertex pairs | Physical rail then named zero | Physical rail now named zero | $t_u$ at that vertex |
| Edge pairs | First sign in a fixed binary input convention | Return sign in that same binary input convention | $x_e+y_e$ |

Here the first column of data for a vertex is a public reference pulse at the first trigger. Its routing uses the physical selector then in effect. The object can write all eight pairs in parallel. This uses a calibrated link between selectors and sign measurements. The cell equations do not derive that link or identify the originator of a pulse.

For the bounds put $a=\ln4$ and $h(s)=a(e^{-s/2}-e^{-as})/(a-1/2)$ for $0\le s\le1$. This READY response increases up to age one and its contribution then decays at rate $1/2$. FIRE requires excess 0.9. The initial pulse contributes $Lh(1)<0.168$ at expiry. At return its residual is below $\epsilon=0.0005$. The clean inequalities are

$$
\epsilon+(C+L)h(1)<0.837,\qquad
\epsilon+(C+U)h(0.720)<0.9<(C+U)h(0.725).
$$

The unique cell that learned the queried port fires in $(0.720,0.725)$. The other stays silent. The pulse currents have ended before ERROR starts.

### A qualified reading is unique

Observe each pair continuously on the same clock, with timestamp error at most 0.001 per event. Relative to $T$, require exactly one measured FIRE across its two cells in $[-13.01,1.31]$ and require its measured date in $(0.715,0.730)$. Monitor with an extra 0.001 on each end. Reject the entire reading if any pair fails. This guard is external to the cell count.

After the protected initial writes, extra admissible inputs to these sixteen cells may cost availability. For **any** qualified reading the reported index is correct. Neither cell has fired in the preceding 13 units. Protection lasts less than 12.5, so both have been READY for at least 0.5. The matching cell's two gains cannot fall below $C,U$. Nonnegative extra inputs cannot prevent a FIRE by 0.725. Thus it must supply the observed pulse.

The silent cell remains READY through age 1.30. Its central port receives a full ERROR in READY. If the sensor is READY on arrival, a full canonical pulse starts its cycle, ending before 1.255. If busy, its current cycle ends by that bound, and even an ongoing ERROR started less than 0.151 before the probe, while the main unit was already READY. The central gain therefore reaches at least $G=Ce^{0.6}$, with the cap above $G$. On any subsequent guarded probe it must fire before 0.46 since $Gh(0.46)>0.9$. It can neither remain silent nor supply the required late FIRE. Two distinct probes on a pair are separated by at least one unit by the central pulse slot. The same late FIRE cannot belong to both. This proves uniqueness of a qualified reading even if the queried outer rail changes. A qualified reading with a negative comparison also spends the opportunity.

### Computing the four relations

For each edge $uv$ give four fresh R cells the respective even patterns $000,011,101,110$. The three ports of a pattern cell are wired to the corresponding output indices of the edge pair and its two vertex pairs, in that order. On a qualified frame each pair has one output pulse. A pattern cell receives three pulses exactly when its pattern equals $(x_{uv}+y_{uv},t_u,t_v)$. Thus one of the four cells fires exactly when $d_{uv}=0$.

A two-input conjunction uses one further fresh cell. Copy one input onto both outer ports and the other onto the centre. Two such conjunctions followed by a third combine the four edge results. At most one of the four pattern sources for an edge is active, so their outputs can share a destination port. The total is $16+16+3=35$ R cells.

Use one unit of delay per connection between layers. Route only comparison emissions starting in $[T,T+1]$ to the first gate layer. All nineteen gate cells are fresh and isolated from other inputs. These are explicit timing and wiring assumptions. Keep the pattern-to-conjunction links closed unless the guard qualifies the frame. The guard finishes by $T+1.311$. Even in a rejected frame no pattern can fire before $T+1.666$, leaving more than 0.35 time units to enable those links. This prevents port conflicts if a rejected frame activates several patterns for the same edge. An invalid frame yields no comparison.

For a fresh gate at most two arrivals give excess at most $(C+L)h(1)<0.9$. Three give a FIRE between 0.666 after the earliest and 0.667 after the latest arrival, since $1.8h(0.666)<0.9<1.8h(0.667)$. The first-layer source times are in $(0.714,0.731)$. The spread grows by at most 0.001 per layer, so all three contributions are still increasing at the upper crossing bound. All MARKs finish before FIRE and all ERRORs finish under protection. For a silent gate no gain rises before the raw currents expire. After three layers the final cell emits in $(5.712,5.732)$ relative to $T$ exactly when the four discrepancies vanish. The timing check and the logic gates do not implement a secret-key protocol.

## 4. When is the actual encounter identifiable?

Assume first that the actual return preserves the four relations in its measured frames. This is a hypothesis about the encounters, not a consequence of the XOR formula. For a fixed object, if exactly one candidate satisfies the relations and the true candidate is present, that candidate is identified. If two candidates have the same transported word, the test alone cannot distinguish them.

For a population, suppose every earlier episode has exactly one return and conversely. Form a bipartite graph of the compatible pairs. Assume any perfect matching of this graph is feasible, with no further constraints. **The actual assignment is identified exactly when the graph has a unique perfect matching.** Given one perfect matching, a cycle alternating between matched and unmatched edges can be flipped to produce a second. Conversely two different perfect matchings differ on a union of alternating cycles. These observations prove the criterion in both directions.

For example, when all records can be expressed in one common material frame, equal normalized words form complete bipartite components. If a word $w$ occurs $n_w$ times on each side, there are exactly $\prod_w n_w!$ assignments. Two encounters with the very same normalized signs already allow two assignments. The records alone cannot tell which one occurred. The graph argument concerns identifiability from available measurements. It does not grant repeated access to the consumed pairs.

The [paired physical experiment](paired-read.md) gives a different observation about which cells actually changed. Neither sign consistency nor an observed change of those cells distinguishes two operators allowed to use the same material apparatus. The distinction between authorization and receipt is treated [separately](receipt.md).

## Reproduction and proof boundary

Run in this directory with Python 3.10 or later and the standard library.

~~~sh
python3 -I -B frame_prism.py > actual-frame-prism.txt
diff -u frame-prism-results.txt actual-frame-prism.txt
(cd ../../learning-manufacture/lean && lake build Audit && lake env lean Audit.lean)
~~~

The script enumerates the sign and transport records, every initial frame for the comparison circuit, all 512 three-by-three compatibility graphs, and all ordered triples of four-bit words for the multiplicity formula. It checks the timing inequalities using outward-rounded rational enclosures. The [Lean source](../../learning-manufacture/lean/FramePrism.lean) states Theorem 1 in difference coordinates and proves the parity criterion for an adjustable transport. The circuit induction and the assignment argument are analytic. No hardware validation is claimed.
