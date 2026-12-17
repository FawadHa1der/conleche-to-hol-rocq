"""Compare the saved source projections. No execution or replay credit."""
import json
from pathlib import Path

folder = Path(__file__).resolve().parent
runner, review = [json.loads((folder / name).read_bytes())
                  for name in ('runner-static.json', 'offline.json')]
if (len(runner) != 17 or review['component_replay_accepted'] is not False or
        any(review[k] != v or type(review[k]) is not type(v) for k, v in runner.items()) or
        review['expected_commands'] != 284 or review['bodies'] !=
        {'new_definition': 91, 'new_recursive_definition': 7}):
    raise ValueError('different source selection or review')
print('All 17 fields agree, including the plan, observer and continuation digests.')
print('No proof run. proof_acceptance=false full_port_complete=false')
