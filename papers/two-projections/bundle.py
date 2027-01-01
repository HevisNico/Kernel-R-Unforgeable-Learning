#!/usr/bin/env python3
"""Package the finite checks from the repository or a previous bundle."""
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile, ZipInfo

HERE = Path(__file__).resolve().parent
FILES = (
    "TESTS.md", "bundle.py", "checks.txt", "verify.sh",
    "charges.py", "disks.py", "guards.py", "pins.py", "projections.py", "width.py",
)


def main():
    data = {filename: (HERE / filename).read_bytes() for filename in FILES}
    for name in ("LICENSE", "LICENSE-docs.md"):
        path = HERE / name
        if not path.exists():
            path = HERE.parents[1] / name
        data[name] = path.read_bytes()
    data["SHA256SUMS"] = "".join(
        f"{sha256(data[name]).hexdigest()}  {name}\n" for name in sorted(data)
    ).encode()

    # Fixed timestamps, modes and uncompressed bytes make a rebuild comparable.
    output = HERE / "verification.zip"
    with ZipFile(output, "w") as archive:
        for name in sorted(data):
            entry = ZipInfo(f"two-projections-tests/{name}", date_time=(2026, 12, 31, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = (0o100755 if name.endswith(".sh") else 0o100644) << 16
            archive.writestr(entry, data[name])
    print(sha256(output.read_bytes()).hexdigest(), output.name)


if __name__ == "__main__":
    main()
