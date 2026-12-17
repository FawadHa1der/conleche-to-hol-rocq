"""Use the complete check_a source comparison with one combined report."""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from rocq_merge_reports import Batch, select

BATCH = Batch('x64-rom-check-agreement-v1', 'x64-rom-check-return-v6',
              'X64CheckAAgreementAssumptions', 8, 32,
              ('x64-rom-check-mapped-v1', 'x64-rom-check-fuel-v1'))

if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    p.add_argument('--stage', action='store_true')
    print(json.dumps(select(BATCH, p.parse_args().stage), indent=2))
