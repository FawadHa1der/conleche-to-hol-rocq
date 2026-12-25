"""Use the count compiler for the policy and typed-call series."""
import argparse
from contextlib import contextmanager
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from count import build as prices

# Rebuild the common prefix and check all of its imported libraries
# again. Lower's exhaustive arithmetic checks are a separate branch.
MODULES = prices.MODULES[:-1] + ["Cliff", "Realize", "Separation"]
TARGETS = ["Count." + name for name in MODULES]


@contextmanager
def series():
    previous = prices.MODULES, prices.TARGETS, prices.inputs

    def inputs():
        sources, queries = previous[2]()
        sources["calls.py"] = prices.bridge.SHA(HERE / "calls.py")
        return sources, queries

    prices.MODULES, prices.TARGETS, prices.inputs = MODULES, TARGETS, inputs
    try:
        yield
    finally:
        prices.MODULES, prices.TARGETS, prices.inputs = previous


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("namedmixed", "front", "bridge", "fresh_directory"):
        parser.add_argument(key, type=Path)
    args = parser.parse_args()
    with series():
        prices.build(*(p.resolve() for p in vars(args).values()))
