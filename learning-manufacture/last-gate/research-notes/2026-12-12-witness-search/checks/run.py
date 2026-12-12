"""Reproduce the finite checks in isolation, without writing into the checkout."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
INCREMENTS = (20, 21, 23, *range(24, 31))
CONTROLS = {
    "check_compressed_oracle_calls.py": [
        "'inputs': 37800", "'accepted': 900", "'inputs': 2624", "'accepted': 644",
        "Paired paths 60 30 2000", "Paired paths 60 60 2000",
        "'phases': 180060", "'phases': 288100",
    ],
    "check_rounded_prefix_observations.py": ["278040 149520", "61600 6160", "16016"],
    "check_swap_price.py": ["30720", "40960", "89376", "0.09013877"],
    "check_one_fixed_bit.py": ["60 18 10 depth 6", "22140", "2336", "[1, 2, 0, 1]"],
    "check_initial_letters.py": [
        "0.2724668", "0.2116443", "0.1852455", "14880", "1500", "600",
        "373 248 125", "2683 1601 1082", "19307 10978 8329",
    ],
    "check_dossier.py": [
        "[178, 178, 178, 178]", "[15, 16, 16, 16]", "1327104", "projections 27",
        "comparisons 216000", "Two-base cases 18, ambiguous 8",
    ],
    "check_local_claims.py": ["2047", "1/3", "length 66", "3360"],
    "check_public_challenge.py": [
        "Correlations 64, repeated roots 8, signed noisy tables 128",
        "Exact weighted mask comparisons 18",
        "A5 ideal ranks 59 through power 18",
        "Feedback paths 32768",
    ],
    "check_affine_decoders.py": [
        "Star triples 216000",
        "Ideal ranks [59, 59, 59, 59, 59, 59, 59, 59, 59]",
        "Hosts, generating sets, minimum sets 1024 24284 8871",
        "Error patterns 256",
        "Isolations per key out of 4096 [3360, 3360, 3360, 3360]",
    ],
    "check_threshold_votes.py": [
        "Terms 50 constant on 81 words", "Good half-pairs 18/81, max near sum 399999999",
        "Removed one singular value above 10000", "Restrictions 120 on 60 symbols",
        "Noise and fourth moments 100, error constant checked exactly",
    ],
    "check_prediction_lists.py": [
        "Cell patterns 48620 decoding lengths 9", "Ordered products 3600",
        "Unsigned cuts and covariance 120", "Isolated endpoint cuts 500",
        "Signed cuts and traces 100", "Gain configurations 120000 passing 4514",
        "Four-wise sign ranks 2516", "Weighted laws 40 hashes 256 signs 128",
    ],
    "check_prediction.py": [
        "GCD 1", "Ranks modulo 2, 3 and 5 [49, 48, 49]", "Requested letters matched 35000",
        "All letters matched 245000 on 5000 words", "Centered identities 144",
        "Nonidentity elements with full normal closure 59", "balanced off-curve points 240",
    ],
    "check_quadratic_certificates.py": [
        "Matrix checks 87480", "Graphs 300", "Affine trace tests 409600",
        "Pair capacity patterns 763", "Tenfold differences 120 cube corners 122880",
        "Exponent arithmetic passed",
    ],
    "check_state_production.py": [
        "dimension 7 subspaces 43435 isotropic 0", "dimension 6 subspaces 788035 isotropic 343",
        "Quadratics 2097152 max correlation 36/64", "Producer/input pairs 12800",
        "Code distances 16/64 256/4096", "126 affine halves, best 56/64",
        "Projection and class-union examples 60",
    ],
    "check_second_term.py": [
        "Weighted baselines 10496 anchored transversals 167936",
        "Transversal counts 28672 alternatives 4",
        "Corner comparisons 20410 zero cubes 2860 deleted copies 4480",
    ],
    "check_joint_tests.py": [
        "Guarded tables and anchors 131072", "Coefficient substitutions 12800",
        "Neighborhood cases 29565 with crossings 21180",
        "Closure comparisons 4096 filtered families 160 with unmarked rows 46",
        "Outside triples, qualifying families 973 extensions 53520",
        "Matching products 5776 majority restrictions 433",
    ],
    "check_two_closures.py": [
        "205379 ordered triple differences, ranks 59, 59, 59",
        "65536 comparisons, 6 slope changes, 96 private selection trials",
        "6561 conjunctions, 300 masks, 1787 active disagreements",
        "List sizes: 512 64 8 1", "full ranks 2 through 256",
    ],
    "check_production_paths.py": [
        "Weighted terms: 663552 restrictions", "Ternary self-overlap: 432",
        "Reverse expansion: 7800 circuits, 71104 histories with labels, 20288 with reuse",
        "Products of sums: full ranks 2 through 256, 96 weighted restrictions",
        "Combined serial and block control: 30 DAGs", "All finite checks passed.",
    ],
    "check_shared_products.py": [
        "Closure: 69584 support families", "Affine decomposition: 8656",
        "Protection: 15300 affine predicates", "Majority: 8 full-rank half-cubes",
        "Conditioned differences: 780 families", "Anchored mixtures: 12728",
        "Gate substitutions: 2560 paired evaluations and 5192 answer changes",
        "Disjoint column bases: 200 laws", "Evaluation orbits: 8192",
        "All finite checks passed.",
    ],
    "check_arbitrary_conjunctions.py": [
        "All support families 65536 nonempty selections 47038",
        "Crossing families, two-step bounds 3000",
        "Inverse coordinates 720 paths 245760 non-nested failure checked",
        "Subset choices 4845 admissible 3545", "Conditional product cases 28800",
        "Hybrid coefficient cases 33328", "Chronological checks 64",
        "Nonempty prefix combinations 255 maximum derivative rank 128",
    ],
    "check_shared_conjunctions.py": [
        "Support families 65535 closures 7", "Screen chains 3416 heavy incidences 9696",
        "Ordered product pairs 32400 conditioned corners 16",
        "Thinned differences 5106 requiring nonzero background 2602",
        "Anchored pairs 38880 common rejections 5550",
        "Incomparable extensions 24 core-parity cases 50",
    ],
    "check_conjunction_volume.py": [
        "Packet parities including boundaries 2058", "Small parity trees, leaves 324",
        "Balanced paths with padding 90", "Dense predicates at the last exposure 4320",
        "Freeze families and windows 158844 order-dependent 48158",
        "Dyadic charges 32768", "Two-slice rank controls 36", "Shared tree windows 630",
    ],
    "check_indicator_support.py": [
        "Order-three shifts 20, generating partners 36",
        "Random supports 12, all 9 last positions at degree 47 checked",
        "Overlapping repair n=108060, k=3, sites=124", "Frozen indicators 3600",
        "Nonzero Boolean tables through four switches 65808",
    ],
    "check_parity_repair.py": [
        "Pattern selections 1536 baseline pairs 19683", "Interpolation cases 88560",
        "strict-boundary failures as expected 3240", "One-gate tests 3000",
        "Prefix inequalities 11520", "Overlapping-row assignments 4096", "Tree counts 2401",
        "Affine isolation distributions 255", "independent 8-subsets 12870",
        "block 4 supports detected 65535", "Thinning estimates 992",
        "Residual dimension counts 10", "masked affine functions 2048 minimum 511",
    ],
    "check_one_gate.py": [
        "Corners 8, transitions 1800", "lost points [976, 315, 924]",
        "Balancing coefficients [2047, 1280] six slices, monomials 16462",
        "Synthetic loss families 8", "Ranks of augmentation powers [59, 59, 59, 59, 59, 59, 59, 59, 59]",
        "Balanced triple cubes 16, corners 524288 nonzero sums 10",
    ],
    "check_loss_and_masking.py": [
        "A5 binary ranks [59, 59, 59, 59, 59] compensations 4320",
        "Contracted pair patterns by defect [(0, 1), (1, 5), (2, 11), (3, 16), (4, 4)]",
        "Four-position pair configurations 93 third-row hit splits 993",
        "Label strings 1092 19-column mean 262143/262144",
        "Pin 0 words 6435 moments 11", "Pin 1 words 6435 moments 11",
        "Original traces 128", "('replays', 512)", "Paired-block hit profiles 46",
        "Invertible binary 3 by 3 matrices 168 restriction pairs 10752",
    ],
    "check_cover_counterexample.py": [
        "A5 multiplier triples 216000", "Nonzero code frequencies 127 weights 4 12",
        "Code inputs 16384 tag and guess equality pairs 16384",
        "Six-bit quadratics up to sign 2097152 peak gap 9/16",
        "loss sizes [0, 0, 0, 0, 0, 64]", "loss sizes [0, 0, 0, 0, 0, 448]",
        "Seven-bit class ranks [29, 29] nonconstant slices 126 exact cost 7/6",
        "Hypergraphs 1024 satisfying the interval condition 378",
    ],
    "check_differences.py": [
        "Local types 68", "rectangles [37, 1]", "pivot histories 81152 terminal 64657",
        "Bilinear Fourier identities 1365", "Ordered compensations 432000",
        "64 cubes, corners", "Local rank cases 1200 protected by rank 625 sharp cost 3",
        "Chebyshev grid tests 1920", "Fixed block, pin and character cases 64",
        "individual predictions 1024 best mass 9/16 substitution checks 4096",
    ],
    "check_exceptional_addresses.py": [
        "Cubic evaluation subsets of sizes 4 and 5 [70, 56]", "Selected bits with fixed offsets 32768",
        "Mixed differences at the original corner 1024", "Toy list systems 1296 peak 2",
        "Maximal collections 873 hits needing capacity 448", "Layer quantifiers 512",
        "Weighted collision cases 46656", "Five-block choices 301", "Encoding and sampling bounds 1200",
    ],
    "check_constant_cover.py": [
        "Blocked Horner 32768 offset vectors 256", "Repeated list tests 65536",
        "Closure pairs 4096 distinct closures 24", "Reverse assignments 729",
        "Maximal classes 2461 ties 774 excluded supports 30362",
        "Translated triple differences 512 rank 59", "Two-loss families 32768",
    ],
    "check_two_losses.py": [
        "rank 54 -> 81", "32 paired squares", "8 exact extension checks on 8192 inputs",
        "2048 values checked", "123 post-gate comparisons", "2046 affine slice/degree pairs",
    ],
    "check_transfer.py": [
        "[(15, 15), (15, 15), (15, 15), (15, 16)]", "Negative linear ranks [6, 7, 8]",
        "Negative subsets per layout 32768", "Exact final readout checked on all 16 points",
    ],
    "check_exact_loss.py": [
        "32 decoder fiber lifts", "4096 mixed terms including 1568 nonzero unary corrections",
        "23808 gluing evaluations", "Negative control at degree q passed", "kernel dimension 47",
        "4096 background adjustments and 8192 anchored reconstructions", "168 invertible matrices",
    ],
    "check_finite_lists.py": [
        "6480 description size checks", "23841 budget and threshold pairs", "2048 bin indicators",
        "896 duality cases", "256 affine hashes", "512 quantifier checks",
        "100 routing tests, 5050 unique assignments", "8 synchronized traces on 8192 binary evaluations",
    ],
    "check_batches.py": [
        "Augmentation ranks [59, 59, 59]", "16 closures, 8 full systems of 99 columns",
        "59049 sound for even parity 512", "[(136, 37), (120, 37)]",
        "Majority 5 ranks [1024, 1024]", "[(118, 118), (129, 129), (143, 143), (158, 157)]",
        "Cumulative losses [0, 0, 0, 8192]",
    ],
    "check_sparsity.py": [
        "Cyclic collisions 19683 distinct translates 200",
        "Intersecting families 1500, reduction steps 3522",
        "Packet parities 2047 balanced paths 126",
        "Parity tree 1225 leaves 2048 monomials, degree-four witness 35",
        "Signature minima [2, 4, 8, 16]", "Switch products 13, nonzero monomials 16384",
    ],
    "check_adaptive_queries.py": [
        "Omission tests 11264 nontrivial repairs 242 restored tests 45056",
        "Adaptive paths 27 cell assignments 23328",
        "Shared corner samples 9216", "Budget and sampling margins passed",
    ],
    "check_relabeled_pin.py": [
        "Final readout cases 1024 fiber sizes and ranks [(136, 37), (120, 37)]",
        "Triple differences at -1, 0, 1 [4, 56, 4]",
        "Exact reweighting, projected masses 735",
        "Successful pairs 480, free orbits 8 fallback orbit 60",
        "Conjugated mask evaluations 216000",
    ],
    "check_batch_extension.py": [
        "-99/20000 -47/5000 -2/125",
        "24494 coarsenings, 14537 with first visits also coarse defects, 63103 nonempty joint charges",
        "27 distinct binary inverses of size 19 and 450 nonzero entries between different closures",
        "14336 dyadic scale and frozen group checks",
        "30 majority balls after partial fixing, all full rank",
        "3025 invertible changes to a group parity under partial fixing",
        "6144 anchored cylinder restrictions",
    ],
    "check_adaptive.py": [
        "13328 greedy omission tests and 109 nontrivial repairs",
        "10104 exact conditional cylinder probabilities", "5440 coupled difference cubes",
        "64 equiprobable adaptive transcripts for both pins",
    ],
    "check_relabeling.py": [
        "1024 readout checks and both quadratic ranks 37", "10 full-rank majority halves",
        "60 translations and every partial conditioning through six frame units",
        "480 trivial pair stabilizers and two regular conjugation orbits",
    ],
    "check_switch.py": [
        "A5 pairs 1770 all ranks 118",
        "Paired product sizes [60, 284, 1404, 2916, 3600] minimum ninth multiplicity 31888514484",
        "Three-letter affine words 512 minimum weight 6",
        "Interpolation K 1 leaves 1 monomials 1",
        "Interpolation K 2 leaves 9 monomials 11",
        "Interpolation K 4 leaves 1225 monomials 1563",
        "Selector states 4 off-selector failures 2 polarization cases 131072",
    ],
}


def one_file(directory, pattern):
    matches = list(directory.glob(pattern))
    if len(matches) != 1:
        raise RuntimeError(f"Expected one file matching {pattern}, found {matches}")
    return matches[0]


def run(directory, script, markers=(), args=()):
    env = dict(os.environ, OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1",
               PYTHONHASHSEED="0", PYTHONUTF8="1")
    print(f"Running {script}", flush=True)
    job = subprocess.run([sys.executable, "-B", script, *args], cwd=directory, env=env,
                         text=True, encoding="utf-8", stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT)
    if job.returncode or any(marker not in job.stdout for marker in markers):
        print(job.stdout, file=sys.stderr)
        raise RuntimeError(f"Failed check or missing result in {script}")
    if markers:
        print(job.stdout.rstrip())


def main():
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise SystemExit("Run without -O and unset PYTHONOPTIMIZE.")
    import numpy as np
    print(f"Python {sys.version.split()[0]}, NumPy {np.__version__}")
    with tempfile.TemporaryDirectory(prefix="kernel-r-") as directory:
        temp = Path(directory)
        for script in HERE.glob("*.py"):
            if script.name != "run.py":
                shutil.copyfile(script, temp / script.name)
        for number in (21, 22):
            fixture = one_file(HERE, f"Kernel-R-increment-{number}-*-results.json")
            shutil.copyfile(fixture, temp / fixture.name)
        for number in INCREMENTS:
            script = one_file(temp, f"Kernel-R-increment-{number}-*-check.py")
            run(temp, script.name)
            if number >= 24:
                ref = one_file(HERE / "expected", f"Kernel-R-increment-{number}-*-results.json")
                output = temp / ref.name
                if json.loads(output.read_bytes()) != json.loads(ref.read_bytes()):
                    raise RuntimeError(f"Regenerated values differ in {output.name}")
                print(f"Matched {ref.name}")
        for script, markers in CONTROLS.items():
            run(temp, script, markers)
        certificates = ("cubic63.json", "quadratic_dual63.json")
        for filename in certificates:
            shutil.copyfile(HERE / filename, temp / filename)
        run(temp, "verify_cubic63.py", [
            "77184 pairs, 16800 usable", "Dual verified on 16 odd lists and all 49 x 49 entries",
            "Packet multiplicities checked at 1023 parameter pairs",
        ])
        run(temp, "check_cubic63.py", [
            "basis 345 restricted 324 sum of kernels 45 contains 1 False",
            "basis 740 restricted 695 sum of kernels 190 contains 1 False",
            "basis 2465 restricted 1666 sum of kernels 1650 contains 1 True",
            "Monomial counts [965, 957, 568, 253]",
        ], args=("--write", "rebuilt.json", "--dual", "dual.json"))
        for name, output in zip(certificates, ("rebuilt.json", "dual.json")):
            if json.loads((temp / output).read_bytes()) != json.loads((HERE / name).read_bytes()):
                raise RuntimeError(f"Regenerated certificate differs in {name}")
            print(f"Matched {name}")
        shutil.copytree(HERE / "recovery", temp / "recovery")
        run(temp / "recovery", "run_checks.py", [
            "Matched guard.cnf", "check_seven_positions.py passed",
            "test_public.py passed", "test_linear.py passed",
            "check_forest.py passed", "check_pairs.py passed", "selector/check.py passed",
        ])
        shutil.copytree(HERE / "slots", temp / "slots")
        run(temp / "slots", "run_checks.py", [
            "check_lifts.py passed", "check_ranks.py passed", "check_slots.py passed",
            "check_public.py passed", "check_choice.py passed", "check_six.py passed",
            "check_threshold.py passed",
        ])
    print(f"Passed {len(INCREMENTS) + len(CONTROLS) + 15} programs, 9 JSON comparisons, "
          "13 transcript comparisons and 1 DIMACS comparison.")


if __name__ == "__main__":
    main()
