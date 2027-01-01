# When does repeated recall reveal a hidden past?

**Kernel R · 30 December 2026 · Reproduction files**

Extract [verification.zip](verification.zip) and work inside `repeated-recall-tests`. The same commands work in `papers/repeated-recall` in a checkout of the paper branch. After installation of the optional numerical dependencies, no network connection is needed.

## Finite checks

Use a POSIX shell and Python 3.10 or later with assertions enabled.

```sh
sh verify.sh
```

The runner compares standard output to [checks.txt](checks.txt). All six programs use only the standard library. The results are finite checks of proof steps and implementations. They do not prove statements quantified over all readers.

| Program | Scope |
| --- | --- |
| [enclosures.py](enclosures.py) and [check.py](check.py) | Training orders, energy and protection conditions, then a targeted regression for the interval arithmetic in the earlier training check. Cross-check all 44 evaluated ages, including the regression point. |
| [timing.py](timing.py) | Rational enclosures for all three thresholds, 16 mask types by enumeration, residual charge, narrow-band strategy for one to four copies, and independent initial log-gain offsets in the specified box. The time labels A, B, C and C* correspond to F, L, C₀ and C* in the paper. |
| [families.py](families.py) | All 65,808 nonempty binary families on one through four coordinates. Compute the three parameters, run the optimal prediction tree twice for each target, check distinct conversion sets and verify the capacity maxima at quotas 1, 2 and 3. |
| [thresholds.py](thresholds.py) | Eleven thresholds, ten copies per address. Four strategies on 100 cyclic, grouped and permuted requests. Check every answer and, where required, equality of all replay patterns after each answer. |
| [disclosure.py](disclosure.py) | Exact rational transition probabilities for 128 three-bit readers, including events of probability zero. The test compares the common reporting rule, uniform errors at the endpoint and uniform errors strictly inside the middle interval. It includes the one-bit example with t equal to the budget. |
| [persistence.py](persistence.py) | All 273 families through three bits for separation by columns and initialization with no extra reader state. Full cubes up to five bits for equality in the list bound. A separate enumeration covers 75,528 deterministic monotone maps for whole tours. |

**Correction to the inherited training check.** The two arguments used to bound the subtracted exponential in the [earlier check](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/01957527a8fcd0f47cef63143ed9a286cefa5fed/papers/hidden-actions/check.py) were reversed. The former lower endpoint even exceeds the upper endpoint at age 1/2. Our copy uses the smaller exponent coefficient for the upper bound on the subtracted term, and the larger for its lower bound. The independent tighter certificate uses a longer series. The original conclusions about the two training orders and their firing ranges still pass. The simulator is unchanged.

## Continuous equations

The reference run uses CPython 3.12.16 and the versions in [requirements.txt](requirements.txt).

```sh
python3 -m pip install -r requirements.txt
python3 -B conversion.py
```

[hybrid.py](hybrid.py) adapts the slot driver from the first study. It verifies the SHA-256 digest of the original [cell.py](../../learning-manufacture/dichotomy/read-at-entry/cell.py) before loading it. The standalone ZIP includes those exact bytes. [conversion.py](conversion.py) trains every pair from the initial conditions. No trained gains are injected. H1 encodes zero and H2 encodes one.

[simulation.txt](simulation.txt) records eight S,Q calls per history at nominal settings and under four fixed draws of offsets. Old lessons occur between some calls. The narrow-band trial uses a fixed late report in consecutive slots. Its fifth answer fails for H1. The equal-replay trial ends with an exhaustion marker on the third call, after comparing all five ordinary output pairs after each call. The numerical tests use tolerances. The last digits may depend on the platform.

## Archive integrity

Run `python3 -B bundle.py` from the paper directory or from an extracted archive to build a copy of the test ZIP. Timestamps, ordering and modes of the stored files are fixed. The original ZIP contains a SHA256SUMS manifest. If available, `sha256sum --check SHA256SUMS` verifies an extracted copy.

The scripts are under the repository MIT license. Documentation and results follow its CC BY 4.0 terms. Both license files are in the archive.
