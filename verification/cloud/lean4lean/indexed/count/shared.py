"""Check the shared four-target result with the arithmetic compiler."""
import argparse
from contextlib import contextmanager
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from count import pure, replay

MODULES = ["Chain", "Normal", "Search", "Certificate", "Shared"]
TARGETS = ["Count." + name for name in MODULES]


@contextmanager
def series():
    previous = pure.MODULES, pure.TARGETS, pure.inputs

    def inputs():
        sources, queries = previous[2]()
        sources["shared.py"] = pure.SHA(HERE / "shared.py")
        return sources, queries

    pure.MODULES, pure.TARGETS, pure.inputs = MODULES, TARGETS, inputs
    try:
        yield
    finally:
        pure.MODULES, pure.TARGETS, pure.inputs = previous


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fresh_directory", type=Path)
    args = parser.parse_args()
    with series():
        replay.run("pure", args.fresh_directory.resolve(), [])
