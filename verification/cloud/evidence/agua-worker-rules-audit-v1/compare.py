"""Select the complete worker report including parameter and rule extensions."""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from rocq_merge_reports import Batch, select

BATCH = Batch('agua-worker-rules-audit-v1', 'agua-worker-list-stores-v2',
              'AguaLWorkerRulesAssumptions', 177, 618,
              ('agua-worker-name-audit-v1', 'agua-worker-rules-start-v1'))

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument('--stage', action='store_true')
    print(json.dumps(select(BATCH, parser.parse_args().stage), indent=2))
