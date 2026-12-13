# Kernel R · Who chooses the witness?

*13 December 2026 · Research draft for review*

[Read the argument](NOTE.md) · [Twelve-page paper](witness.pdf) · [Earlier first-bit experiment](../first-bit/README.md) · [Checks](run_checks.py) · [Results](results.txt)

Can a reader who sees every public rule explain a large fraction of its choices with one satisfying assignment? The answer depends on who chooses the assignment.

| Experiment | Guarantee proposed in the note |
| --- | --- |
| A hidden word sampled uniformly from $K$ candidates before two independent challenges | With $N$ possible raw Boolean addresses and a retained message of at most $b$ bits, the mean score is at most $2/3 + \sqrt{2N 2^b/(9K)}$, even with unlimited computation. |
| Any one satisfying word explaining a complete table on a calibrated grid | For an advantage fixed before building the grid, a deterministic algorithm lists every qualifying word in polynomial time. A polynomial-time reader producing such a table for every satisfiable formula exists iff P = NP. It may change positions on every call. |

A public cancellation rule beats 2/3 on the grid without learning a word. The size condition in [section 5](NOTE.md#5-a-polynomial-set-of-challenges) matters. The unmodified independent challenges and the new deterministic grid are different experiments. These results leave P versus NP open.

[How far can public choices go?](../public-choices/README.md) examines a stronger cancellation rule, proves a simultaneous bound for long free words and sharpens the sufficient size in the deterministic grid experiment.

## Running the checks

From this directory, use Python 3.12 or 3.13 with assertions enabled. All checks use the standard library. The last one imports the [M2 compiler](../history_windows.py), [raw cover search](../check_windows.py), [labels](../partial.py) and [rotating stages](../first-bit/frames.py) in this checkout.

```sh
python3 -B run_checks.py > actual.txt
diff -u results.txt actual.txt
```

## Decoder and its preconditions

1. [field.py](field.py) constructs a polynomial basis over the ternary field. Elements are integers whose base-three digits encode coefficients, starting with the constant term. Field arithmetic uses lookup tables for these small tests.
2. [coherence.py](coherence.py) expands indexed challenge pairs and translates signed counts to rational upper bounds. The table contains one answer or an erasure per cell. The callback receives two expanded vectors. For a reader that uses public indices directly, tabulate its answers in the same index order. The cancellation control demonstrates both input conventions. Within a side the address must consistently name the same raw Boolean variable, with any literal sign already decoded. The decision to submit a valid address may depend on both challenges.
3. [interpolate.py](interpolate.py) builds the homogeneous linear system, checks its solution, and lists the binary polynomial roots by coefficient substitution. Multiplicities use the binomial expansion in characteristic three.
4. The function `decode` uses callbacks for verification and actual agreement only after constructing the algebraic list. Supply exact rational thresholds with `Fraction`. An insufficient interpolation margin raises an error. It gives no answer on satisfiability. The routine `sufficient_field` gives a conservative field size before sampling. The code targets small exact cases because the worst-case polynomial bounds are large.

## Experiments

| File | Purpose |
| --- | --- |
| [check_hidden.py](check_hidden.py) | A 12-state dynamic program counts residues using public coefficients. A separate enumerator and norm identities check the result. |
| [check_list.py](check_list.py) | Three planted readers supply changing positions, two simultaneous explanations and an intentionally noisy control. The noisy reader uses the known answer on a third of the calls. All candidate lists are compared with brute force. |
| [check_threshold.py](check_threshold.py) | Public cancellation, a one-address test at the sufficient field size, a multiplicity-two interpolation with 12 corrupted symbols and a case that must be inconclusive. |
| [check_stress.py](check_stress.py) | Seeded tests of binary root lists and score bounds with arbitrary local offsets, erasures and both truth values. |
| [check_m2_grid.py](check_m2_grid.py) | Full replay of 81 distinct M2 boards for a single free bit. The selector is deliberately given the consistent word 1 and exposes a signed reading of a slack variable. The decoder only receives its translated answer. |

[results.txt](results.txt) records the integrated run. The scripts do not provide a general SAT predictor or settle P versus NP.
