# Deriving the lesson reference from the incoming pulses

**Kernel R · 22 December 2026 · Research note for review**

[Clocked core](README.md) · [Wiring](burst.py) · [Inequalities and layouts](burst_check.py) · [Recorded checks](burst_checks.txt) · [Hybrid tests](burst_sim.py) · [Recorded runs](burst_simulation.txt)

The clocked construction uses a marker at the beginning of each presentation. Can the cell network supply that marker? The first incoming pulse gives a time origin, but the network has no direct access to its date. A binary tree can collect the pulses into one event. The key difficulty is that a late pulse can still be active when a collecting cell reopens. We bound its remaining contribution and then align the data to the event the tree actually produced.

## Claim and input convention

Let $m=2n+3$ be the number of named inputs. Each burst consists of one canonical pulse on each line in a nonempty subset. Write $t$ for the **first** arrival in that burst. All its arrivals lie in $[t,t+0.29]$. Successive first arrivals are separated by at least 24 time units. There are no other inputs. Burst dates may be irregular. Idle time needs no marker and has the effect of an empty step.

Use the [cell law, preparation and link model](README.md#which-cell-model) of the clocked core. In particular, wire delays are fixed offsets plus extra lag in $[0,0.01]$ for data and $[0,0.02]$ for references. The extra lag can vary between deliveries. We assume passive delays with storage, unrestricted copying, fixed pulse shape and thresholds, and the same design-specific $\pm0.3\%$ ranges about each specified gain and cap center. New ports have equal birth and cap **centers**. The actual birth gain may be below its cap. No cell is reset between presentations.

**Proposition.** For every finite history satisfying this convention, each of the following networks implements the projected state transition and output of [IState.stepL](../../../lean/NativeInterface.lean#L644-L678). The only external signals are the named inputs. Each cell has at most two connected input ports.

| Construction | Range | Extra cells before the core | Additional timing requirement |
| --- | --- | --- | --- |
| Binary collector | $m\le8192$ | $m+\sum_{j=1}^{h}\lceil m/2^j\rceil$ | None beyond the link model above |
| Local comparisons and calibrated merge | Every finite $m$ | $O(m^2)$ | Installed delay tolerance per merge stage at most $0.20/h$ |

Here $h=\lceil\log_2 m\rceil$. Both constructions have logarithmic depth. The first generates one reference per burst. The second generates one only for a singleton. For every generated reference at time $c$, the emitted lines are exactly those of the returned lesson, each once in $[c+L,c+L+0.29]$, where $L$ is the core's slot depth. A return of `none` gives silence. There are no other outputs. The latency relative to $t$ can vary. The bounds below locate $c$.

This is a proposed mathematical refinement through the driver outputs. The proof uses the clocked core as a lemma. The timed argument awaits independent review and is not formalized in Lean. Neither construction is a free-running oscillator. The receiver's timing obligations and unrestricted external traffic remain separate questions.

### How often can the core run?

We will use a slightly stronger consequence of [the core's reuse argument](README.md#2-timing-independent-of-tree-depth). Consecutive reference dates can be as close as **22.30**. In the local slot of any core cell, every input expires before 4, every firing occurs before 4, and recovery after a firing ends before 17 with no active input. On silence the residual by the next slot is at most

$$
0.9 e^{-0.5(22.30-4)} < 10^{-4}.
$$

The sensor, energy and register bounds are unchanged. Each physical cell has one fixed slot offset. Different stages can work on different bursts concurrently.

## 1. Binary collection with bounded delay

Group successive children in pairs at each level, starting at the inputs. A last unpaired child goes through a cell with one connected port. Each edge has zero offset and up to $0.01$ extra lag. Use the first $h$ levels of this table. The numbers in the four middle columns are time bounds.

| Level | Gain center $g$ | Earliest $\ell$ | Earliest alone $p$ | Latest $u$ | Safe tail age $d$ | Maximum arrival skew $S$ |
| --- | --- | --- | --- | --- | --- | --- |
| 1 through 11 | 4 | 0.087 | 0.190 | 0.196 | 0.500 | 1.490 |
| 12 | 3.2 | 0.112 | 0.250 | 0.260 | 0.400 | 1.609 |
| 13 | 2.8 | 0.130 | 0.300 | 0.311 | 0.340 | 1.767 |

The smaller gains at the last two levels delay a lone early firing and reduce the charge available in a late tail. This allows more skew with the same link tolerances.

**First emission.** Use the [pulse response](README.md#1-local-inequalities) $H$, threshold above rest $T=0.9$, residual allowance $\eta=10^{-4}$, pulse rate $a=\ln4$ and $g_\pm=(1\pm0.003)g$. For each row the rational bounds give

$$
\eta+2g_+ H(\ell)<T,\qquad
\eta+g_+ H(p)<T<g_-H(u).
$$

Relative to the first arriving pulse, two ports cannot fire by $\ell$ and a single port cannot fire by $p$. The first pulse alone forces firing by $u$, even if the second never comes. A silent subtree stays silent.

**Propagation.** Set $A_0=B_0=0$ and use the row of level $j$ to update

$$
A_j=A_{j-1}+\ell_j,\qquad B_j=B_{j-1}+0.01+u_j.
$$

Relative to the earliest active leaf in its own subtree, a level-$j$ cell fires in $[A_j,B_j]$. For the upper bound, follow a child containing that leaf. For the lower bound, no child can receive an earlier leaf. At a level-$j$ cell with two occupied children the arrival skew is therefore at most

$$
S_j=0.29+B_{j-1}+0.01-A_{j-1}.
$$

The $0.29$ is needed between siblings. It does **not** enter the latest root bound because the root has a path from the first pulse at $t$.

**Why there is no second emission.** Recovery lasts more than $1.83$ after FIRE. For skew at most $0.83$, both inputs expire before reopening. For a larger skew, only the first port contributes before FIRE, since $u<0.83$. Reopening occurs later than $p+1.83$ after the first input. In every row,

$$
S_j+d<p+1.83.
$$

If the last pulse is still active at reopening, its age $\tau$ exceeds $d$. The first pulse is gone. The charge restarts at exactly $r$. The remaining waveform keeps its original age, so its maximum contribution is bounded by

$$
g_+ e^{-a\tau}H(1-\tau)\le g_+e^{-ad}H(1-d)<0.882<T.
$$

Indeed $H$ increases on $[0,1]$ and charge decays after expiry. This also covers a recovery rate that changed during protection. The last port's gain cannot change during its own pulse. Induction over levels now gives exactly one root event at a date $R$ in $t+[A_h,B_h]$. At height 13 this interval is $t+[1.199,2.857]$.

### Realigning all the named inputs

For each line use one coincidence cell with both port centers $w=0.925G_*$, where $G_*=T/H(1)$. Send the original line through offset $A_h$ and the root through offset $0.31$. Their respective arrival windows, when present, are

$$
t+[A_h,A_h+0.30],\qquad R+[0.31,0.33].
$$

The reference is always later. Its separation from a present data pulse is at most $B_h-A_h+0.33\le1.988$. The following strict inequalities cover all gaps through $1.99$.

$$
\eta+w_+[H(1)+H(0.03)]<T,\qquad
w_-[H(0.30)+\min\{H(0.30),H(2.29)\}]>T.
$$

The first also excludes a firing from the reference alone. With both pulses, the cell fires once between $0.03$ and $0.30$ after the reference. Both inputs have expired before reopening. Any change in recovery during MARK stays within the assumed bounds. The output window is $R+[0.34,0.63]$. Therefore **take $c=R+0.34$**. Every active line is present exactly once in $[c,c+0.29]$. Each old clock wire now comes directly from the root with $0.34$ added to its offset. The original link lags into the core still apply.

**Reuse and size.** At every height $B_h-A_h\le1.658$. Consecutive core reference dates thus differ by at least $24-1.658=22.342$. All collector and alignment inputs expire before $t+5$, including the inputs to subtrees whose first leaf is late. All firings occur before that date as well. If a tail is admitted after reopening, the bound above puts it below threshold at expiry. Otherwise a firing restores rest by $t+18$. Any residual after the last input decays to at most $0.9e^{-19/2}<\eta$ by the next burst. The auxiliary and energy bounds from the core apply throughout. This gives the induction over bursts.

For $n=1500$ there are $3003$ lines, $3006$ collector cells and $3003$ alignment cells. Together with the $61{,}545$ cells of the core this gives **67,554 cells**. The largest odd line count in the certified range is $8191$, giving $n=4094$ and $184{,}281$ total cells. The height bound is sufficient. No optimality is claimed.

## 2. Arbitrary finite size with calibrated merge links

For this variant only, first compute a signal for each line $x$ meaning “$x$ is the only active line”. This works because a set that is not a singleton gives $(\sigma,\mathrm{none})$ in [the transition rule](../../../lean/NativeInterface.lean#L670-L675). Sending no pulse to the core has exactly that effect on the projection. A singleton must still reach the core even when its eventual output will be silent.

### Let each active line time its own comparisons

For each ordered pair $x\ne y$ implement $x\land\neg y$ using the [three-cell veto](README.md#2-timing-independent-of-tree-depth). Use $x$ itself for both reference copies. The dates below describe fixed wires. The circuit never computes $t$ or an arrival time $t_x$.

1. Send $y$ directly to a high OR and $x$ through offset $0.67$. If both are present the OR fires by $t+0.50$, before $x$ arrives. It stays closed through the end of $x$ because $0.29+0.68+1<0.19+1.83$.
2. Send that emission to a selective coincidence cell and send the probe from $x$ at $t_x+[1.30,1.32]$. If $y$ was present the gap is at least $1.30-(0.30+0.20+0.01)=0.79$. When only $x$ was present, the OR fires in $t_x+[0.86,0.88]$ and the gap is at most $1.32-0.86=0.46$. Only the latter passes. With $x$ absent there is no probe and an early pulse alone is silent.
3. An ordinary coincidence cell takes the passing pulse and a second copy from $x$ at $t_x+[2.90,2.92]$. The passing pulse arrives in $t_x+[1.50,2.33]$. The maximum gap is $1.42$. The output is one pulse in $t_x+[3,3.28]$ exactly when $x$ is present and $y$ is absent.

In row $x$, combine the $m-1$ results by a balanced tree of ordinary ANDs. Restore the window at every level using the usual reference at slot offset $0.90$ from $x$. A lone child at the end of a layer goes through the timing cell alone with that reference, advancing one slot. If $x$ is absent the whole row has no timing pulses and its final output is silent.

The three-cell comparisons finish their inputs before $t+5$, so the prefix reuse bound applies. Successive local clocks for the same row are separated by at least $24-0.29$. The slot argument applies separately to every row. At most one row emits. In a singleton burst the unique emission date $z$ lies in

$$
t+3+\lceil\log_2(m-1)\rceil+[0,0.28],
$$

because the sole line arrives at $t$. This prefix uses $O(m)$ cells per row.

### Merge the surviving pulse

Use a binary tree of height $h$, again retaining unary cells. Each merge cell can receive at most one pulse in any burst. It has high ports with center 4. From rest, an isolated pulse on a port with actual gain $g$ causes FIRE at latency $\lambda(g)\in(0.19,0.20)$, the unique solution there of $gH(\lambda)=T$. The whole ERROR interval occurs under protection. The gain stays fixed and the input expires before reopening. The cell therefore returns to **exact** rest, independent of its recovery speed. An unused cell remains there.

For each merge port require the installed wire delay plus $\lambda(g)$ to belong to

$$
[0.22,0.22+\varepsilon],\qquad \varepsilon=\min(0.01,0.20/h).
$$

This is the extra assumption. The ideal offset $0.22-\lambda(g)$ is positive. The [example compiler](burst.py) reads each fixed gain once, estimates the isolated latency by bisection and adds $\varepsilon/4$ to the ideal offset. It allows up to $\varepsilon/2$ extra link lag, leaving $\varepsilon/4$ for error in either direction. The mathematical statement assumes the installed tolerance. Finite-precision bisection is only a numerical illustration.

After $j$ merge levels the emission date lies in $z+0.22j+[0,j\varepsilon]$. To verify reuse without assuming the next cell is ready, predict its next firing date using its isolated latency. Predicted dates on the same level from consecutive singleton bursts differ by at least $24-0.28-0.20=23.52$. Subtracting the isolated latency puts the next arrival more than $23.32$ after the previous FIRE. The previous cell cycle ended within 13 time units and its sensors are ready. Hence the prediction holds, by induction over bursts and levels.

The root fires at $c\in z+0.22h+[0,0.20]$. Use it directly as the reference and add $0.22h+0.20$ to each surviving row's original data wire offsets. Before the old data-link lag, the line reaches the core in $c+[0,0.20]$. This reasoning compares relative times along two paths from the **same** emission $z$. No clock needs to be inferred on an idle or multi-line burst. The core's spacing requirement holds, which completes the proof.

## 3. What the timing convention still supplies

There is a basic ambiguity if the environment supplies neither a grouping convention nor observable delimiters. For $n\ge1$, consider the two distinct letters of a single pair, from the initial state. One presentation containing both leaves the count at zero and produces no output. Two successive singleton presentations give count two and two output lessons. If both groupings are allowed for the identical timed input stream, a deterministic network cannot realize both prescriptions. This observation explains why deriving a reference can remove a separate marker while leaving a real assumption on the input. It gives no lower bound on the particular gap of 24 used here.

## 4. Reproduction

Run in this directory with assertions enabled and Python 3.10 or later. The first command uses only the standard library. The second program uses the existing [event solver](../pcell.py), NumPy and SciPy.

~~~sh
python3 -ESsB burst_check.py > actual-burst.txt
diff -u burst_checks.txt actual-burst.txt
python3 -IB burst_sim.py > actual-burst-simulation.txt
diff -u burst_simulation.txt actual-burst-simulation.txt
~~~

- [Arithmetic and layout checks](burst_checks.txt) use [rational exponential enclosures](bounds.py) for the new inequalities. Integer timing calculations cover each collector width from 3 to 8192. The checker inspects the wiring into the former clock and data ports. For each variant it evaluates the prefix decisions for all 680 input subsets across $n=0,1,2,3$ and checks a further layout at $n=17$. The large binary layouts at $n=1500$ and $4094$ are checked structurally and on five sample input sets per layout. They were not integrated with the numerical solver. The core has [separate state and timing checks](checks.txt).
- [Numerical runs](burst_simulation.txt) cover 12 cases with a pulse still active at reopening, three depth-13 path cases using symmetry and 16 single-cell alignment cases. Each complete variant then processes eight irregular bursts at $n=1$, including two multi-line bursts and a repeated letter. The simulation checks persistent register doses, emission counts, data windows and driver sets. It groups observations by burst for testing and supplies no marker to any cell. The calibrated variant generates six references and the binary variant eight.

These finite checks supplement the argument. They do not establish hardware tolerances or downstream correctness. The new note and code were developed by ChatGPT (OpenAI) for Kernel R.
