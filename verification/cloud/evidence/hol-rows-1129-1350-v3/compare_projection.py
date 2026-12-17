"""Validate the sole change to the two split previews and both downstream previews."""
from pathlib import Path
import json

here = Path(__file__).resolve().parent
old = b'e1296fa4046d3f49aab671ddcbae561dee91ae4b6b907b934ccc8e3bee7c1ba9'
new = b'96c1645d5d0b11f22e2d2ea84c6ad9bf3a2d788e47fd4f300a981fa7d69b15a1'


def compare(folder, label, split):
    before, after = ((folder / f'{label}-{tag}.json').read_bytes()
                     for tag in ('registry', 'projection'))
    result = json.loads(after)
    if split:
        if before.count(old) != 1 or result['observer_sha256'].encode() != new:
            raise ValueError('wrong observer')
        before = before.replace(old, new)
    if before != after or result['full_port_complete'] is not False or result['proof_acceptance'] is not False:
        raise ValueError('preview changed')
    print(folder.name, label, 'only observer changed' if split else 'identical')
    return result


for folder in (here, here.parent/'hol-rows-1351-1417-v1'):
    proposed, reviewed = (compare(folder, label, folder == here) for label in ('runner-static', 'offline'))
    if reviewed['component_replay_accepted'] is not False or any(reviewed[k] != v for k, v in proposed.items()):
        raise ValueError('independent preview')
    print(len(proposed), 'matching fields')
