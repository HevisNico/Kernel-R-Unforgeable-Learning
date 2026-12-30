#!/usr/bin/env python3
"""Build a source-only verification bundle from this checkout or a prior bundle."""
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile, ZipInfo

HERE = Path(__file__).resolve().parent
ROOT = (HERE / "../..").resolve()
CELL = "learning-manufacture/dichotomy/read-at-entry/cell.py"
PIN = "35da8ef3a1edad9df3c539858a4a91c55389337170450755c948ab456ace2e8a"
FILES = (
    "TESTS.md", "requirements.txt", "verify.sh", "bundle.py", "checks.txt",
    "check.py", "timing.py", "enclosures.py", "families.py", "thresholds.py",
    "disclosure.py", "persistence.py", "hybrid.py", "conversion.py", "simulation.txt",
)


def main():
    data = {filename: (HERE / filename).read_bytes() for filename in FILES}
    for path in (CELL, "LICENSE", "LICENSE-docs.md"):
        name = Path(path).name
        source = HERE / name
        if not source.is_file():
            source = ROOT / path
        data[name] = source.read_bytes()
    if sha256(data["cell.py"]).hexdigest() != PIN:
        raise ValueError("Expected the pinned cell.py with LF line endings")
    data["SHA256SUMS"] = "".join(
        f"{sha256(data[name]).hexdigest()}  {name}\n" for name in sorted(data)
    ).encode()
    output = HERE / "verification.zip"
    # Fixed timestamps, permissions and uncompressed bytes keep the archive reproducible.
    with ZipFile(output, "w") as archive:
        for name in sorted(data):
            entry = ZipInfo(f"repeated-recall-tests/{name}", date_time=(2026, 12, 30, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = (0o100755 if name.endswith(".sh") else 0o100644) << 16
            archive.writestr(entry, data[name])
    print(f"{output.name}  SHA-256 {sha256(output.read_bytes()).hexdigest()}")


if __name__ == "__main__":
    main()
