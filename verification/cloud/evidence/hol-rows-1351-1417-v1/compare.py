"""Match the two offline tail previews with each original stage in order."""
import json
from pathlib import Path

here = Path(__file__).resolve().parent
folders = ['1351-1363-v2', '1364-1392-v2', '1393-1404-v3', '1405-1417-v1']


def read(path):
    return json.loads(path.read_bytes())


def encoded(value):
    return json.dumps(value, sort_keys=True, allow_nan=False)


def check(ok, message):
    if not ok:
        raise ValueError(message)


def compare():
    draft = read(here / 'runner-static.json')
    review = read(here / 'offline.json')
    check(review.pop('component_replay_accepted') is False and encoded(review) == encoded(draft),
          'preview disagreement')
    print(len(draft), 'matching fields')
    check(draft['full_port_complete'] is draft['proof_acceptance'] is
          draft['predecessor_checked'] is False and draft['preview_only'] is draft['source_only'] is True,
          'acceptance flags')
    commands = 0
    for name, segment in zip(folders, draft['segments'], strict=True):
        prior = here.parent / ('hol-rows-' + name)
        original = read(prior / 'runner-static.json')
        independent = read(prior / 'offline.json')
        for key in ['preview_only','source_only','predecessor_checked','full_port_complete','proof_acceptance']:
            check(original.pop(key) is draft[key], 'old flags')
        check(encoded(original) == encoded(segment)
              and all(encoded(v) == encoded(independent[k]) for k,v in original.items()),
              'stage metadata changed')
        commands += independent['expected_commands']
        print(name, 'complete source preview matched', original['plan_sha256'])
    check(commands == 36 and draft['commands'] == 24, 'command counts')
    print('commands', commands, 'to', draft['commands'])
    for k in ['sources','exports','declarations','units','type_witnesses','relation_witnesses','statements_changed']:
        check(sum(s[k] for s in draft['segments']) == draft[k], 'changed sum')
        print(k, draft[k])
    print('offline preview only')


if __name__ == '__main__':
    compare()
