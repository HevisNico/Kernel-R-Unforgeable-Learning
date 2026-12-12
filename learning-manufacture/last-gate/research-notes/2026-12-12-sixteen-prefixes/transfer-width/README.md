# Kernel R · Transfer width and local parity votes

A circuit with fixed supports gives a list of assignments by evaluation on isolated source defects. In the other direction, a list gives a circuit by returning the entry indexed by the first failed guard row. The problem is to control the number of times **each** clause fails across the list. The [branch transfer note](../branch-transfers.md) defines the circuit model. The [shared pool note](../shared-pools.md) imposes an additional restriction on which assignments may be used across different formulas. Here the constructor may generate assignments from the current formula.

## Results and scope

| Note | Result | Scope |
|---|---|---|
| [What transfer width buys](list-width.md) | The original guard supplies $2K$ isolated probes. Two completions per probe extend the hardness implication to every $w=o(N)$, including $N/\log N$. The exact pair modification cost remains $K-w$ when the SAT module is attached and the width is feasible. | The uniform builder must work on promised instances. The sharp worst case without a promise uses unsatisfiable formulas. |
| [Simultaneous gains](simultaneous-gain.md) | A deterministic weighted response gives $w\le N/40-\Omega(N^{2/3})$ for five rows per clause and $w\le N/25-\Omega(N^{2/3})$ for the anchored encoding. | Proper satisfiable E3-CNF, explicitly presented encodings, odd $K\ge3$ and sufficiently large $N$. A fixed occurrence bound on the input CNF gives a fixed relative gain. |
| [Wildcards under the promise and transfers at degree three](wildcard-width.md) | The indicator builder reaches $\rho N-\Omega(N^{2/3})$, where $(1-\rho)^3=40\rho$. Width $O(N/\log N)$ on the whole cubic class would put SAT in P. | The proposed gap for correlated stars in §2 needs independent review. The construction and the cubic implication are independent of that gap. |
| [Unanimous votes and global consistency](local-votes.md) | On a prism the shortest failed check has length $L$. Releasing one block of parity equations recovers a verified witness. A separate weighted argument gives a constant gain when rank loss per block stays uniformly below $1/8$ on every nonempty subfamily. | The rank argument assumes individual block consistency. The repair can abstain on other formulas. |
| [Fixed supports and injectivity](general-width.md) | The exact injective width on the cycle with pairs is $\lceil(K+3)/3\rceil$. Affine elimination and rounding give $N/4+O(\sqrt{N\log(2N)})$ on arbitrary signed triples. | The target mark is given. The injectivity requirement includes both orientations of one failed cycle edge and requires valid pairs. |
| [Pinned XOR lists and mixed unary maps](mask-lists.md) | The pinned list coefficient is $1/9$. On a connected coloring family, a coordinatewise rule tolerating one error per clause must supply a solution. A 2-SAT restriction of the truth tables orients eight mixed examples. | The failure count is per target clause. A list with errors need not give a single valid mask. |
| [Solving gated parity arrays](gated-parities.md) | Linear separation of the control signs gives polynomial-time decision and witness recovery with arbitrary parity labels. A verified witness gives width zero. | For each fixed rational $0<\varepsilon<1$, exact satisfaction remains NP-complete for general Latin arrays with $d_*\ge n^{1-\varepsilon}$. The reduction gives no fixed approximation gap. |
| [Joint tests and search on full Latin arrays](../latin-search/README.md) | For $d_*>0$ and $k=n/d_*$, the exact search takes $2^{O(k)}n^{O(\log(2k))}$ time. | The bound is quasipolynomial at $d_*\ge n/\log_2 n$. The reduction keeps $k$ linear in the graph order even as padding increases. |

**Open question.** A fixed positive improvement in the leading coefficient on every promised input of either signed family would imply $\mathrm P=\mathrm{NP}$ by gap decoding. The bounds above leave that question open. [Section 6 of the local vote note](gap-reduction.md) proposes a separate hardness reduction for an additional promise. Its verifier and template arguments require independent review.

## Reproduce the checks

The [full Latin array checks](../latin-search/results.txt) have a separate runner. From the parent directory run `python3 -B latin-search/verify.py`.

From the [parent directory](../README.md), use Python 3.10 or later with assertions enabled. The scripts use only the standard library.

```sh
python3 -B transfer-width/verify.py
```

Compare with [results.txt](results.txt). To run a single suite from this directory, pass its filename to `python3 -B`.

- [check_lists.py](check_lists.py) tests the two list compilers, the modification bound and the counterexamples.
- [check_gain.py](check_gain.py) checks the moment calculations and the constructed transfers, then compares the first-round rules with majority correction.
- [check_global.py](check_global.py) classifies all 65,552 labelings for block orders two and four and checks the prism examples. The largest has 12,096 clauses, 21,168 passing four-row checks, a rank loss of one and zero unsatisfied clauses after repair.
- [check_wildcard.py](check_wildcard.py) compares the inner test with its Fourier expansion, checks weighted wildcard lists and lifts the separated controls to cubic columns.
- [check_general.py](check_general.py) checks the encoder and decoder, affine rounding, local overwrites and the single-control copy trees.
- [check_masks.py](check_masks.py) checks the exact Boolean encoding, compares the four earlier policies and tests the projection argument.
- [check_gated.py](check_gated.py) compares gated parity search with enumeration and the earlier repair. [verify_witnesses.py](verify_witnesses.py) independently evaluates the five stored witnesses.

The list compilers use nonempty formulas on triples of distinct variables with IDs numbered consecutively from one. The unary solver also accepts shorter clauses. The gated solver can recover a connected array from arbitrary positive variable IDs. The list and anchored compilers use dictionaries for words. The block solver uses packed integers with variable one in the least significant bit. The checks verify finite instances and do not implement the proposed reduction.
