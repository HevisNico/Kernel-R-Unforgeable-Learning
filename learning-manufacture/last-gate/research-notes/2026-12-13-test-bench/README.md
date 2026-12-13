# Kernel R · A test bench for the last step

*Research note · 13 December 2026*

The open question of the repository is a superpolynomial lower bound for unrestricted circuits on some family of A₅ hosts ([README, open questions](../../../../README.md#open-questions)). Kernel R already contains tests that any proof of it must pass. They are spread over [HOST-MAP §§1.11–1.12](../../HOST-MAP.md), the requirements (E1)–(E10) and (P1)–(P6) of [TOPDOWN](../../TOPDOWN.md) and the controls in [Witness search](../2026-12-12-witness-search/README.md).

This note collects them into four tests and a scale condition. It applies them to the tools of the repository, adds an easy host for the nine-letter pin and states the combination that no tool reaches. **Nothing here proves a lower bound for unrestricted circuits.**

## 1. Four tests and a scale

Each test comes from a computation that already exists in the repository: an easy algorithm (T1, T2), an oracle circuit (T3) or a small circuit sharing the measured property (T4).

| Test | A proof must | Source |
|---|---|---|
| **T1. Solvable twins** | contain a step that is false for S₃, D₅ and A₄ on random hosts and, in the M2 setting, for C₆₀ and the dihedral group of order 60. | HOST-MAP §1.11 (the solvable twin test) and §1.12 (Controls); TOPDOWN (E8), (E9), (P3) |
| **T2. Easy hosts** | use a host property that fails on an easy host: H′ or H″ for the ternary host, a window host of §3 for the nine-letter pin. | HOST-MAP, Theorem H″; TOPDOWN (E2); §3 below |
| **T3. Oracle gates** | become invalid when O(n) gates of fan-in Õ(n) are allowed. With such gates exact membership costs 4m + o(m) and Gap costs O(κm). | HOST-MAP §1.12, Locality and *Counting cannot close the gap*; TOPDOWN (P5) |
| **T4. Easy look-alikes on the same host** | use a property that the polynomial-size controls on the same host lack. | [Batch interactions §11](../2026-12-12-witness-search/batch-interactions.md), [Exponential sparsity §7](../2026-12-12-witness-search/exponential-sparsity.md), [Production paths §4.1](../2026-12-12-witness-search/production-paths.md), [Joint tests §7](../2026-12-12-witness-search/joint-tests.md); TOPDOWN (E4)–(E6) |

**Scale.** In the M2 form the bound must reach (4 + γ)m native binary gates for arbitrarily large fixed a, with κ = 3(a − 1) and m = n^a. The verifier given a witness costs 4m + o(m), so the argument must charge the search. See HOST-MAP §1.12, *Calibration* and the derived-word *Controls*.

## 2. The tools of the repository

**Fails** means that the cited source shows the key property of the tool also holds for the easy object of the test. **Passes** means that the key step is false for it. A dash means that this note does not decide. The verdicts restate the sources and were not refereed again.

| Tool | T1 | T3 | T4 | Largest conclusion | Source of the verdicts |
|---|---|---|---|---|---|
| Counting of image languages (Theorem 1) | fails: the coefficient is the same for abelian G | fails: the proof holds with oracle gates | — | (3 − 3/a − o(1))m < 4m | HOST-MAP §1.12 |
| k-wise uniformity, small bias, quadratic tests | fails: the Z₃ image is also k-wise uniform | fails | — | AC⁰ and low-degree tests | HOST-MAP §1.12, Locality |
| Degree and coset projection, AC⁰[p] | fails: the twins are hard at AC⁰[p] too | fails: Razborov–Smolensky localises | — | exp(n^{0.0967/d − o(1)}) | HOST-MAP §§1.11–1.12 |
| Row-degree immunity and quadratic transfer | — | — | fails: the relabeled bit g keeps degree immunity on both labels and has a total first loss | zero loss through ⌊cn^{5/7}⌋ gates (proposed) | Batch interactions §11; Nine slots, Theorems 3–4 |
| Sparsity of XORs of conjunctions | — | — | fails: a linear-size circuit has exponential sparsity and zero loss | exp(cn) conjunctions | Exponential sparsity §7 |
| Substitution counts: joins, paths, partners | — | — | fails: an O(r)-gate computation exceeds both thresholds and loses no positive | Ω(log n) joins or a long path | Production paths §4.1; Joint tests §7 |
| Derived-word control, by counting | passes: Φ ≡ e on every solvable group of order < 64 | fails: the same count as Theorem 1 | — | (3 − 3/a − o(1))m, with no search | HOST-MAP §1.12, Controls |
| Essential dependence: the comparator, indicator support | fails for the comparator: its class contains the C₆₀ verifier | passes: the count uses fan-in two | — | 2L − 1; 5.3277n − O(1) | HOST-MAP §1.12; [Indicator support §§1, 4](../2026-12-12-witness-search/indicator-support.md) |

The T2 column is omitted. No source in the table decides it, except through §3 for host-blind properties of the nine-letter pin.

For the last row, T3 holds because a gate of fan-in f lowers an essential-dependence count by a factor f − 1. For the pin, [Indicator support §4](../2026-12-12-witness-search/indicator-support.md) gives a separating set of O(n) complete rows. A single gate reading them computes the pin.

## 3. An easy host for the nine-letter pin

Take any host of ordered nine-tuples of distinct positions in [n] and add the n − 8 **window rows** W_j = (j, j + 1, …, j + 8). Call the result a *window host*. Adding rows refines the fibres of the public map, so a window host is identifiable whenever the host it extends is.

**Proposition.** On an identifiable window host with t further rows, the pin has native circuits of size O(60⁸(n + t)) plus a balance test. In particular it has polynomial-size Boolean circuits.

*Proof.* Fix eight seed letters z_1, …, z_8. Window W_j gives z_{j+8} = (z_j ⋯ z_{j+7})⁻¹ Y_{W_j}. Maintaining the product of the last eight letters costs three native gates per step. Check every row and the balance counts. On the promise the true word passes, and identifiability makes it the only candidate that passes. Read its pivot letter. There are 60⁸ seed choices. ∎

**Which host properties survive?** All rows except the n − 8 windows are unchanged, so every statement about the original rows alone still holds. Small-set expansion of the kind used in [Nine slots §9](../2026-12-12-witness-search/nine-slots-and-one-exact-loss.md) and [Batch interactions §3](../2026-12-12-witness-search/batch-interactions.md) fails. Indeed v consecutive windows visit only v + 8 positions, so two of them visit 10 < 6 · 2. On a random host the seed sets of [Choosing initial letters](../2026-12-12-witness-search/choosing-initial-letters.md) have size Θ(n^{6/7}/log n). Here eight seeds suffice.

**Consequence for T2.** An argument for the nine-letter pin must use a property of the host that fails on window hosts, such as expansion of every small set of rows. A property of the pin alone cannot pass T2.

## 4. Three new candidates

### 4.1 Commutator depth

*Idea.* An exact circuit for A₅ membership must compute iterated commutators. The sixfold commutator vanishes on every solvable group of order < 64 (HOST-MAP §1.12, Controls, in Lean).

- **T1 passes.** The key step is false for every twin.
- **T2 fails.** It is a property of the group alone. On H″ the A₅ target has a decoder of size O(n) (Theorem H″).
- **T3 fails.** With O(n) search oracle gates the verifier only multiplies, at 4m + o(m) gates.

*Verdict.* It is excluded by T2 and T3.

### 4.2 The derived-word predicate by essential dependence

*Setting.* This is the derived-word control of HOST-MAP §1.12. The inputs are a witness z ∈ Gⁿ and outputs y ∈ G^m. The predicate is P(z, y) = ∧_j [y_j = Φ(∏_{s_j} z)], where Φ is the sixfold commutator with (2 3 4). Every vertex lies in some scope.

**Claim** (elementary). For G = A₅ every native circuit of fan-in two for P has at least m + n − 1 gates. For a solvable group of order < 64, P = ∧_j [y_j = e] and m − 1 gates are necessary and sufficient.

*Proof.* P depends essentially on every input. For y_j, change it at a satisfying input. For z_v, take a scope containing v. Its product is a bijective function of z_v and Φ is nonconstant on A₅, so some value of z_v changes the predicate. A function with N essential inputs needs N − 1 gates of fan-in two. On the twins Φ ≡ e removes the witness. ∎

- **T1 passes,** since Φ ≡ e on the twins.
- **T3 passes.** With gates of fan-in f the count drops to (N − 1)/(f − 1).
- **Scale fails.** The gain over the twins is n = m^{1/a} gates and the witness is given, so nothing is charged to the search. The counting version of the same control gains (2 − 3/a)m but localises.

*Verdict.* T1 and T3 can hold together. In the repository they do so only at a gain of n gates.

### 4.3 Swap sensitivity of the pin

*Idea.* By (21) of [Nine slots §17](../2026-12-12-witness-search/nine-slots-and-one-exact-loss.md), an exact b flips under every swap of the pivot with a nonidentity position outside D. Count how many public rows such flips must read.

- **T2 fails.** The identity holds on every host, including window hosts, where the pin has polynomial-size circuits (§3).

*Verdict.* It is excluded by T2.

## 5. The combination that no tool reaches

Read the table of §2 together with §4:

- every tool that passes T3 is an essential-dependence count, capped by the number of inputs; its group-sensitive form in §4.2 gains n gates;
- the only tool that passes T1 at linear scale is a count of functions, and it localises;
- every property measured on traces or representations fails T4.

**Open target.** Find an argument with all of the following properties:

1. a step that is false for the solvable twins of order 60;
2. it becomes invalid with O(n) gates of fan-in Õ(n);
3. it uses a host property that is false on H″ and on window hosts;
4. it is false for g and for the zero-loss controls;
5. it charges more than γm gates to the search in the M2 form.

Such an argument for arbitrarily large fixed a would give NP ⊄ P/poly through Corollary 3 of M2 and the calibration in HOST-MAP §1.12. None is known.

## 6. Reproduction and scope

Run `python3 -B checks/check_bench.py` from this folder with Python 3.10 or later. It uses the standard library and takes a few seconds. The [transcript](checks/results.txt) records the output.

- **Part A** builds 30 window hosts with n = 60, 120, 180 and t = 3n random rows. It recovers each balanced word from its true seeds and counts the native gates of propagation. It rejects 14,160 single-letter seed changes and 6,000 random seed tuples. It confirms that two consecutive windows visit 10 positions.
- **Part B** finds that the sixfold commutator with (2 3 4) has an image of size 7 on A₅ and fixes the identity, under both multiplication conventions. This agrees with the Lean statement in HOST-MAP. On 20 hosts with n = 18 and m = 40 it certifies 1,160 essential inputs of the derived-word predicate by explicit flips.

The verdicts of §2 restate the cited sources. Sections 3 and 4.2 are elementary arguments with finite checks, and the finite checks do not certify asymptotic statements. This note does not prove a lower bound for unrestricted circuits and does not resolve P versus NP.
