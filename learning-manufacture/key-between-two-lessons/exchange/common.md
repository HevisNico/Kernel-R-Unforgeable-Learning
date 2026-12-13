# Can we make the measurement anonymous before the first active device?

[Comparison](README.md) · [Circuit](common.py) · [Source fixtures](inputs.py) · [Arithmetic checks](dither.py)

Two private drivers each apply a voltage to a common node through a resistor. Behind that node a conventional window detector decides whether exactly one pulse arrived early. Each endpoint remembers its own choice. The receiver has no labelled clock, separate current mirror or per-port learning state. This is a control for the agreement task alone. It does not learn from isolated pulses.

This proposal concerns a passive observer, two honest readers, intact messages and correct split decisions. The **two branches must remain private up to the node**, including the individual drivers, amplitudes, timing controls, return currents and all separately accessible wiring. Only the common node and downstream equipment are public. This assumption on the circuit boundary does most of the work.

## 1. What reaches the receiver?

Let $G_A,G_B$ be constant conductances, $v$ the joint voltage and $v_A,v_B$ the driver voltages. The complete drive current is

$$
G_Av_A+G_Bv_B-(G_A+G_B)v.
$$

With identical source waveforms at a given arrival time and equal conductances, exchanging the two drivers on any subset of splits leaves this equation unchanged for all time. Consequently any downstream response determined by this input, its prior state and independent randomness has the same law, even with device mismatch and memory. This gives the symmetry required for [the exact 266-orientation result](../one-sample/visible.md#1-three-individual-observations). Source impedance must stay fixed during pulses and idle time.

An exact voltage observation may distinguish two slightly different levels. A wide digital decision margin alone gives no privacy guarantee. The next construction deliberately randomizes amplitude, with an explicit cost in private randomness.

### Two examples of overlapping amplitudes

Call the private bit at a split the *orientation*. Give the observer both effective amplitudes in time order, even when the real pulses overlap. Require identical normalized pulse profiles at a given time, including their edges. The complete common drive can be reconstructed from the amplitudes, the counts, the schedule and the fixed conductances. Public gaps must not encode an orientation. The controller must not export any additional branch information.

- **Five levels per endpoint, equal resistors.** A chooses uniformly from 1.15, 1.17, 1.19, 1.21 and 1.23 V. B uses 1.17, 1.19, 1.21, 1.23 and 1.25 V. Each chooses independently on every call and independently of the times. Under either orientation there are 25 equally likely ordered amplitude pairs. In 16 pairs both levels belong to the common four. These pairs have identical probabilities under both orientations. The other nine identify the orientation in the enhanced record.
- **Continuous amplitudes, up to 2% conductance ratio error.** Each driver draws a fresh independent uniform voltage on $[1.14,1.26]$ V. Divide the effective currents by the smaller conductance. Let $s$ be the larger conductance divided by the smaller, $1\le s\le1.02$. The two intervals are then $[1.14,1.26]$ and $[1.14s,1.26s]$. On the square of their intersection the two joint densities agree. The common probability is $(126-114s)^2/(12^2s)$, decreasing to more than $16/25$. This is an ideal continuous source assumption. Digital rounding, jitter and amplitude-dependent edge shapes need their own overlap analysis.

Both give a simulation of the whole downstream observation. At each split independently reveal its orientation with probability $p=9/25$. On the remaining probability $16/25$ use a common law independent of the orientation. With excess overlap, use only the required part of the common law. On a reveal sample the residual distribution using the orientation. The independent flags and all revealed orientations suffice to simulate the amplitudes and then the downstream dynamics. This reasoning does not require independent measurement noise or a reset of downstream memory. It does require the specified fresh input laws. Applying a small arbitrary gain error to the **discrete** example can destroy its exact overlap.

## 2. A 256-bit result from 800 splits

Use independent fair binary choices and the public split flags. Keep the first $r=800$ splits and abort if there are fewer. For their common string $X$, A takes its choices and B complements its choices on these positions. Use the first 799 chronological flags, **including zeros**, as the public seed $D$. Compute $K=[I_m\mid T_D]X$ over the binary field with $m=256$ using [the existing map](../rejected-trials/link.py).

Allow $t=9$ extra individual orientations to be read adaptively, even after the seed is known. Write $E$ for the indices in the independent reveal simulation. With $E$ fixed, a sufficient condition for exact uniformity under every such query path is that every nonzero row combination of the matrix has more than $t$ nonzero entries outside $E$. Indeed, deleting the disclosed columns then leaves full row rank. All undisclosed orientations remain independent fair bits on each query path. We may grant the extra flags, the public counts, the revealed coordinates, the unused orientations and the independent simulation coins.

For a **uniform** seed each nonzero row combination $u$ has row vector $(u,uT_D)$, whose high part is uniform by the fresh diagonal argument in the [earlier rank proof](../one-sample/visible.md#2-a-channel-that-may-depend-on-the-orientation). Take a union bound over $u$. Counting all vectors of weight at most $t$ outside $E$, even including those with zero low part, gives

$$
\Pr(\text{bad rank}\mid E)
\le 2^{m-r+|E|}\sum_{j=0}^t\binom{r-|E|}{j}.
$$

This counts supports directly. Averaging over the independent flags, a chosen set of $j$ positions must be outside $E$ while each other position contributes an expected factor $1+p$. As in the previous protocol, at each available length at least $r$ the seed is uniform **before** selection. Drop the success condition when bounding the joint probability of success and a bad rank. Shorter lengths contribute zero. Charge distance one on bad ranks. On success at the benchmark, for the actual observer view $V$ and independent uniform $U_m$,

$$
\Delta((K,V),(U_m,V)) \le
\frac{2^{m-r}}{1-2^{-128}}
\sum_{j=0}^t\binom rj(1-p)^j(1+p)^{r-j}
<2^{-130}.
$$

This is an average over successful views. An individual transcript may require a separate check. The argument is an application of binary linear coding and public-seed extraction. Related approaches include [wiretap channel II](https://comlab.ecs.syr.edu/private/wiretap/Ozarow1.pdf) and [secure relaying](https://arxiv.org/pdf/1206.3392).

### Accounting for the randomness

At either benchmark bias 1/4 or 3/4, [variable local extraction](../one-sample/visible.md#3-variable-local-lengths-and-exact-availability) with 3,000 draws each and a cap of 2,209 calls gives abort probability below $2^{-128}$. This count **excludes** the independent amplitude source. With unlimited fair choices, even 2,208 calls miss the availability target for 800 splits.

For the five-level example we can charge all randomness to the same biased tapes. Require a fixed length $c=2209$ on success. A uniform digit 0 through 9 encodes a command by parity and an independent level index by integer division by two. With $n$ draws, in every local weight class retain the largest multiple of $10^c$ ranks. Abort locally on the remainder. Reduce the accepted rank modulo $10^c$ and use all $c$ digits including leading zeros. Put

$$
R=\sum_{j=0}^n 3^{n-j}\left(\binom nj\bmod 10^c\right),
\qquad B=\sum_{j=0}^{799}\binom cj .
$$

The abort probability is $1-(1-R/4^n)^2(1-B/2^c)$. The negative base-two logs are 127.994273 at 10,323 draws and 128.000662 at **10,324**. This threshold is specific to separate extraction of a full uniform digit string conditional on each weight. Variable-length rules and other physical sources may give different costs.

## 3. Electrical checks and limitations

[common.py](common.py) uses two 10 kΩ branches, a common 10 pF capacitance, two SKY130 comparators at 0.30 and 0.90 V, a three-input NAND, a latch, an inverter and a 10 fF output load. There are 40 explicit receiver MOSFETs. The skew run changes one resistor to 10.2 kΩ. The 1.8 V rail, drivers, bias current sources, references and clocks are ideal. Individual source paths are outside the observation model. This control uses its own 50 µs period without the learner's training phase or shunt. Its energy or transistor count cannot establish a full system cost advantage.

The 20 µs pulses start at 4.1 µs or 7.2, 8.0 or 8.8 µs later, with 10 ns edges. A fixed strobe from 9.1 to 9.3 µs selects the middle voltage. [The reduction](shared_trace.py) checks the source levels, the comparator inputs and outputs from 9.0 to 9.4 µs, the public bit throughout 39.5–40.5 µs and reset at 48–49 µs. [The archive](shared.csv) contains extrema by command and gap. The tests at the interval endpoints sample circuit behavior. They do not prove a continuous range guarantee.

| Experiment | Resistance ratio | Correct flags | What varies |
|---|---:|---:|---|
| Endpoint levels | 1 | 96/96 | Limits of the two offset voltage intervals, three gaps, two device seeds |
| Conductance skew | 1.02 | 96/96 | Both ends of the common voltage interval, three gaps, two device seeds |
| Continuous run | 1 | 2,209/2,209 | Five discrete levels per side, three gaps, device seed 2002 |

The smallest measured distance to a window boundary was approximately 0.240 V across these runs. The long transient spans 110.45 ms at a maximum step of 500 ns. It uses 2,044,801 saved time samples. Of 1,142 split decisions the first 800 went into the two matching 256-bit results. The 192 short checks are separate from that agreement calculation.

The long case uses a public pseudorandom fixture with separate amplitude choices. Agreement uses the actual [sampled flags](flags.txt) from a single transient, with the first event first. Each endpoint uses only its own commands and those public flags. Input generation, hashing and checking are software. The fixture contains no private entropy. No resulting key is stored.

### A check on this particular public pattern

For the discrete model, 513 of the first 800 splits in the fixture have both amplitudes in the common alphabet. The following algebraic check asks what would hold for genuinely random inputs with this pattern. The amplitudes and commands in this fixture are public.

1. Restrict the matrix selected by the flags to the 513 ambiguous columns. Find two disjoint bases of 256 columns. [dither.py](dither.py) uses a fixed column order chosen for this certificate. It never changes the map or the public flags.
2. Suppose a nonzero row combination has weight at most nine on the 513 columns. On at least one of the bases its weight is at most four. Row-reduce on that basis. The combination is now a sum of one through four rows. Check all one- and two-row sums directly.
3. Partition the 257 nonbasis columns into seven blocks. In each block append zero to the list of projected rows. Check that the 32,896 pairwise XORs are nonzero and distinct. Then no three or four distinct rows sum to zero in that block. Such a sum has weight at least seven off the basis and at least three on it, a contradiction.

Thus every nine additional coordinates still leave full rank on this pattern. This finite check presupposes the exact overlap and observer boundary. It makes no claim about an observer with individual branch access or about the physical probability of the pattern.
