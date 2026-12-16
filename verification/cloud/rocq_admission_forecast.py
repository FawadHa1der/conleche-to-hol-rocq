#!/usr/bin/env python3
"""Estimate memory pressure before staging a joint Rocq check. Read-only.

The two observations use the same graph and different file-cache states.
A margin is a planning estimate only. linux_job still measures live headroom.
"""
import argparse
import hashlib
import json
from pathlib import Path

from linux_job import memory_sample
import rocq_incremental as inc

EVIDENCE = Path(__file__).resolve().parent / 'evidence'
# The preflight and actual kernel admission for each of the two launches.
OBSERVATIONS = {
    'agua-effects-audit-v1': (
        '59b3fc81d913837c991958418b26381c797a7aeb1ea631e65e03730fb210891d',
        '04ecc733c75502d8f9d489a5dec964c9a98069bf96d31831648ee5dc65efab3e'),
    'agua-effects-audit-v2': (
        '5767f0331fca6cd198ad6b4d1928f2f18a84b1d4c89beeae96146d4ca1bd11c4',
        'eb4714f0e428caa881788f01e69683eae5554f904b209d45b1d0b68ad43dcd1f'),
}


def pinned(path, expected):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != expected:
        raise ValueError(f'changed admission evidence {path}')
    return json.loads(raw)


def observed_costs(evidence=EVIDENCE):
    costs = {}
    for name, (pre_sha, at_sha) in OBSERVATIONS.items():
        pre = pinned(evidence / name / 'preflight.json', pre_sha)
        at = pinned(evidence / 'rocq-admission-forecast-v1' / (name + '.json'), at_sha)
        if (pre['profile'] != 'agua-effects' or pre['policy'] != inc.policies('agua-effects')
                or pre['closure'] != inc.EFFECTS_CLOSURE_SHA256
                or (pre['modules'], pre['targets']) != (7032, 94)
                or pre['memory']['utc'] >= at['utc']):
            raise ValueError('wrong graph, resource policy or time order')
        costs[name] = pre['memory']['effective_headroom_bytes'] - at['effective_headroom_bytes']
    return costs


def forecast(profile, sample, evidence=EVIDENCE):
    if profile not in inc.joint_profiles():
        raise ValueError('expected a joint audit profile')
    available = sample['effective_headroom_bytes']
    if type(available) is not int or available < 0:
        raise ValueError('invalid headroom')
    costs = observed_costs(evidence)
    budget = max(0, *costs.values())
    policy = inc.policies(profile)
    required = policy['rss_cap_bytes'] + policy['reserve_bytes']
    margin = available - required - budget
    return {
        'profile': profile, 'memory': sample, 'kernel_admission_bytes': required,
        'observed_staging_bytes': costs, 'estimated_staging_bytes': budget,
        'estimated_margin_bytes': margin, 'estimated_shortfall_bytes': max(0, -margin),
        'scope': 'Two prior launches. Cache state and the next graph can change the cost.',
        'admission_decided': False, 'proof_job_run': False, 'recursive_kernel_checked': False,
        **inc.FLAGS,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--profile', required=True, choices=inc.joint_profiles())
    args = parser.parse_args()
    print(json.dumps(forecast(args.profile, memory_sample()), indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
