# Kernel R · Two passes to recover all hidden signs

*Research note for review · 12 December 2026*

**Result.** With the unsigned layout given, two extra runs suffice to recover every hidden sign. Even unlimited computation after one extra run can leave two instances with opposite forced openings. Each run may omit any number of attempts.

Use the [first and last writer construction](README.md) with its unsigned layout disclosed. The input masks of the Q lessons are hidden. The observer knows the IDs, both original recordings and the supports independent of literal signs. One experiment starts empty, follows a subsequence of one original order and reports changed ports on each retained attempt. Any number of attempts may be omitted. Later omissions may depend on the observations. The question is whether the information determines the surviving opening when exactly one works. Ignore computing time for this observation count.

## 1. Two passes recover all signs

Each literal occurrence $s$ has a probe $Q_s$ on a clause port $g_s$, a private port $z_s$ and a port $p_{b,s}$ for its sign $b$. At most two probes use the same $g$. Colour them with different colours when they share $g$. In the experiment for one colour, for each selected occurrence omit the early owner of $g_s$ (M or H), its Z and its F. Keep the $p_0$ singleton. The removed F would have filled $p_1$. No selected probes compete, and every unselected probe remains blocked by its own Z. A selected probe writes exactly for a positive literal. All signs are known after at most two passes. This batches the three-omission test of [§4](README.md#4-what-can-be-learned-by-intervening-on-the-recordings). The number of omitted attempts in one pass is unrestricted.

## 2. A single pass can miss the forced bit

Fix marked $x$ and this unsigned layout, with occurrences in the order shown.

$$
(y,z),\quad (y,x),\quad (y,x),\quad (z,x),\quad (z,x).
$$

For a signed literal $u$, the pair $(u\lor x),(u\lor\neg x)$ forces $u$. The pair $(\neg u\lor x),(u\lor\neg x)$ links $u$ to $x$ by equality. Both use the same unsigned layout for a given variable.

Before the first probe for $y$, nothing depends on any sign. Fix the protocol and consider that first probe. Its attempt and the occupations of its possible input ports are determined.

- If some sign of $y$ makes this probe write, choose such a sign. Its write blocks the following $z$ probe at their common clause port. Use the two $y$ clauses to force the chosen $y$ literal false, and link $z$ to $x$. Vary only the sign of $z$ in the first clause. The observations stay identical. The two formulas force opposite values of $x$.
- If neither sign of $y$ can make its probe write, including when it is omitted, vary that sign. Keep $z$ positive in the first clause, force $z$ false and link $y$ to $x$. The two observations again agree and the forced bits differ.

Within each pair of instances, only the unobserved sign differs. All later decisions of an adaptive protocol agree by induction. The two original journals coincide across the instances because the original Q attempts are blocked. Thus two additional passes are necessary in the worst case and sufficient for information, even though finding a repair after the signs are recovered can still require search. This argument uses the order in the supplied recordings and a known unsigned layout. It does not impose a two-run bound on arbitrary unknown supports. When supports are public there is no sign-reading step.

## 3. Reproduction

Run `python3 -B signs.py` in this directory. The [program](signs.py) imports the original [builder, simulator and cover enumerator](check.py). It tests all 32 masks for the first probe and its four potential blockers. Only the statuses of M0, Z0.0, P0.0.0, F0.0 and Q0.0 can affect that probe. For every constructed pair the test compares the original and intervened journals for both openings and enumerates repaired covers. It also checks the two-pass rule on 3,304 signed formulas with all three marks and both openings, for 19,824 recordings. See the [recorded output](signs-results.txt).

The pass count measures access to hidden signs. With public supports the observer knows the signs from the start. In either case, choosing a successful repair on all forced instances in polynomial time remains open.
