"""Regenerate the two successful ML scripts from the integrated HOL sources."""
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
import diagnose_hol_chained as chained


def main():
    review = json.loads((HERE / 'review.json').read_bytes())
    passed = [trial for trial in review['trials'] if trial['last_marker'] == 'CHAINED_END']
    if [trial['tag'] for trial in passed] != ['initial1', 'spine8']:
        raise ValueError('unexpected trial set')
    for trial in passed:
        names, _, units = chained.prepare(chained.sources.ROOT.parent / '.proof-native',
                                          trial['case'], trace=True, repair=True)
        expected, = [v for k, v in trial['hashes'].items() if k.endswith('/diagnose.ml')]
        if sha256(units['diagnose']).hexdigest() != expected or len(names) != trial['completed']:
            raise ValueError('different generated trial ' + trial['tag'])
        print(trial['tag'], len(names), expected)


if __name__ == '__main__':
    main()
