"""Create the source-only preprint ZIP from the repository's paper directory."""

from argparse import ArgumentParser
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="Destination ZIP path")
    args = parser.parse_args()
    paper = Path(__file__).resolve().parents[1] / "paper"
    names = (
        "main.tex",
        "figures/two-fixing-tail.pdf",
        "figures/coefficient-growth.pdf",
    )
    files = {name: (paper / name).read_bytes() for name in names}
    with ZipFile(args.output, mode="x", compression=ZIP_DEFLATED) as archive:
        for name, content in files.items():
            archive.writestr(name, content)


if __name__ == "__main__":
    main()
