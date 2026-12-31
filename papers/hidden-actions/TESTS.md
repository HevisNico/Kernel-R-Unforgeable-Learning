# When can a hidden past still choose an action?

**Kernel R · 30 December 2026 · Reproduction files**

The verification archive in [PR 167](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/167) contains the programs, the original three-port cell simulator, reference output and licences. Extract the archive and work inside `hidden-actions-tests`. The same commands work in `papers/hidden-actions` in the repository. No GitHub access is needed to run the extracted programs once the dependencies are installed.

## Run the finite checks

Use Python 3.10 or later with assertions enabled and a POSIX shell. The four programs run by this command use only the standard library.

```sh
sh verify.sh
```

The runner compares the output with [checks.txt](checks.txt).

| File | Scope |
| --- | --- |
| [check.py](check.py) | Rational enclosures of the exponential response, training and slot bounds, including the two-strong-port case after a write |
| [reserve.py](reserve.py) | All nonempty families of binary words of lengths 1 to 3, for one or two requests per address, with and without visit numbers |
| [controller.py](controller.py) | Two persistent reader states, a separate adversarial recursion, dictionary and compact constructions |
| [transfer.py](transfer.py) | Numerical checks of 320 delay responses through depth 256 and the learned example with matching first derivatives |

## Correction to the pulse certificate

The [previous checker](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/01957527a8fcd0f47cef63143ed9a286cefa5fed/papers/hidden-actions/check.py) reversed the endpoints for the subtracted exponential in `h(t)`. For positive ages, the largest value of exp(−αt) occurs at the smallest α. The lower bound on the difference must subtract that largest value. The prefactor α/(α−1/2) decreases with α, so its lower bound still uses the largest α.

The corrected check rejects reversed intervals at every evaluated age. At age 1/2 it also checks containment against the identity exp(−log(4)/2) = 1/2. The earlier formula reversed the interval at that age. The training orders, crossing intervals, margins and conclusions on pages 5, 6 and 15 are unchanged. The reference outputs and simulator have not changed. Use the archive containing this correction when reproducing the certificate.

## Run the continuous cell model

The reference run uses CPython 3.12.16. The versions of NumPy and SciPy are recorded in [requirements.txt](requirements.txt). For a clean Python 3.12 environment run the following in a POSIX shell.

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
python3 -B hybrid.py
```

If the dependencies are already installed, only the last command is needed. Compare the output with [hybrid.txt](hybrid.txt). Some last digits may vary. The program checks thresholds, interval membership, choices and changes of learned parameters directly. The optional `--nominal-only` skips the four random perturbation draws.

- Each training order starts from the same birth conditions. The eight commands per order and five initializations give 80 trials. Inputs arrive together. Command trials preserve the gains and recovery parameters.
- The 48 mask controls apply each of 16 masks to one triple from each of three reached gain pairs.
- The last two lines test the firing-only reader of Proposition 7. It starts each call on the left. The network retains every update between calls. After history H1 the reader answers H1, H1, H2 with one, one and zero writes. After H2 it answers H2 on all three calls without writing. Thus this protocol guarantees the first two answers. The upper bound for **all** resetting readers is a mathematical argument on page 15.

The simulator [cell.py at the original commit](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/6c9488247d0734d3dd3e366c1cb8602e516ffc8d/learning-manufacture/dichotomy/read-at-entry/cell.py) is unchanged. [hybrid.py](hybrid.py) checks its SHA-256 before loading it. Keep LF line endings. A local copy next to the driver takes precedence over the repository path. The file can also be supplied with `--cell PATH`.

## Integrity and scope

The archive includes `SHA256SUMS`. On systems with GNU coreutils, run `sha256sum -c SHA256SUMS` inside the extracted folder. To rebuild the archive run `python3 -B bundle.py`. The builder uses a fixed list and includes no PDF, personal data files or installed Python environment.

Code follows the MIT licence in `LICENSE`. Documentation and results follow CC BY 4.0 as detailed in `LICENSE-docs.md`. These checks concern the stated mathematical models. They do not constitute a hardware experiment or formal proof of the general theorems.
