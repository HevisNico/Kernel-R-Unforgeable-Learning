"""Reproduce the full note. Optional comparison against Kernel R's own transition."""
import argparse
import importlib.util
from pathlib import Path
import check
import recorder
import gap


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    p = argparse.ArgumentParser()
    p.add_argument('--reference',type=Path, help='kernel-R research/order-necessity/closure.py')
    args = p.parse_args()
    if args.reference:
        spec = importlib.util.spec_from_file_location('reference',args.reference)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        check.external = module.step
    check.verify()
    print('Successful instrumented paths checked in both orders:',recorder.test(check.read))
    gap.verify(check.read)
    print('Full suite including the reporters, transitions:',check.calls)
    print('All checks passed.')


if __name__ == '__main__':
    main()
