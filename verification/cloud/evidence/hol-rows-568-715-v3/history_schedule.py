"""Source-only order check for the 561 catalogue rows from 568 through 1128.

Match the exact original ML dependency edges and occurrences of newly
declared HOL heads in quotations. This lexical check identifies scheduling
constraints. It does not typecheck terms or certify the replay.
"""
import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = (HERE.parents[3] if HERE.parent.name == 'evidence'
        else Path('/workspace/conleche-to-hol-rocq'))
PLAN = ROOT/'verification/logs/hol-native-dynamic-knot-restoration-plan-v1.json'
CATALOG_SHA = 'aee92daa2b854e9c0c8f1218bd8cf7ea224ab9422ffe10e081ee3a03b3cdcdf5'
DEFER = (603,604,606,612)
DEFERRED = ('Source_container_generated_history','Source_container_recursor_history',
            'Source_container_history_state','Source_generated_recursor_history')
OWNERS = {
    'source_generationReady': 701,
    'source_graphRecReadings': 750,
    'source_lfpCtorParameterCoverage': 915,
    'source_lfpCtorResultCoverage': 917,
    'source_lfpCtorReturnArityCoverage': 918,
    'source_lfpCtorValueCoverage': 919,
    'source_lfpInjectionCoverage': 926,
    'source_lfpPositiveIndexCoverage': 1112,
    'source_fittedGraphKit': 1128,
}
TOKEN = re.compile(r'\(\*.*?\*\)|"(?:\\.|[^"\\])*"|\x60[^\x60]*\x60',re.S)
DEFINITION = re.compile(r'^let\s+\w+\s*=\s*new_(?:recursive_definition\s+\w+|definition)'
                        r'\s*\x60\s*\(?\s*(?:![^.]+\.\s*)*(\w+)\b',re.M)


def need(ok,reason):
    if not ok:
        raise ValueError(reason)


def read(path,digest):
    data = path.read_bytes()
    need(path.resolve(strict=True) == path and hashlib.sha256(data).hexdigest() == digest,
         'changed or aliased source '+str(path))
    return data


def verify_schedule(order, requires):
    need(len(order) == 561 and set(order) == set(range(568,1129)), 'missing or duplicate source')
    seen = set()
    for i in order:
        need(requires[i] <= seen, 'unready provider at row '+str(i))
        seen.add(i)
    need(order == [i for i in range(568,1129) if i not in DEFER]+list(DEFER), 'unexpected order')


def audit():
    plan = json.loads(read(PLAN,CATALOG_SHA))
    all_rows = plan['ordered_units']
    index = {e['unit']:e['order'] for e in all_rows}
    need(len(index) == len(all_rows) and list(index.values()) == list(range(1,len(all_rows)+1))
         and list(index) == plan['closure']['topological_order'], 'wrong catalogue')
    need(tuple(index[u] for u in DEFERRED) == DEFER, 'changed deferred units')
    heads, quotes, edges = {'source_fueledRun':568}, {}, {}
    for row in all_rows[567:1128]:
        i,unit = row['order'],row['unit']
        path = ROOT/'hol-light'/(unit.lower()+'.ml')
        need(row['host_source'].endswith('/hol-light/'+path.name), 'changed source path')
        data = read(path,row['host_source_sha256']).decode()
        plain = TOKEN.sub(' ',data)
        clean = TOKEN.sub(lambda m:m[0] if m[0].startswith('\x60') else ' ',data)
        quotes[i] = set(re.findall(r'\b\w+\b',' '.join(re.findall(r'\x60([^\x60]+)\x60',clean))))
        names = DEFINITION.findall(clean)
        need(not any(x in plain for x in ('\x60','(*','*)','"'))
             and not re.search(r'\b(?:define_type|new_axiom|new_constant)\b',plain)
             and len(re.findall(r'\bnew_inductive_definition\b',plain)) == int(i == 568)
             and len(re.findall(r'\bnew_(?:recursive_)?definition\b',plain)) == len(names),
             'unaccounted declaration in '+unit)
        for name in names:
            need(name not in heads and (name.startswith('source_') or name in ('c_unionTagged','c_unionSet')),
                 'unknown or repeated head '+name)
            heads[name] = i
        deps = set(row['dependency_units'])
        need(deps == {d for values in row['dependencies'].values() for d in values},
             'wrong ML dependency set')
        edges[i] = {index[n] for n in deps & index.keys() if index[n] >= 568}
        need(all(j < i for j in edges[i]), 'ML schedule is inconsistent')
    need(len(heads) == 157, 'unexpected declaration count')
    requires, future = {}, {}
    for i in edges:
        used = quotes[i] & heads.keys()
        requires[i] = edges[i] | {heads[k] for k in used if heads[k] != i}
        later = {k:heads[k] for k in used if heads[k] > i}
        if later:
            future[i] = later
    need(future == {603:OWNERS,612:OWNERS}, 'different later declarations')
    targets = {603,612}
    for i in range(568,1129):
        if requires[i] & targets:
            targets.add(i)
    need(targets == set(DEFER), 'wrong clients of historical definitions')
    order = [i for i in range(568,1129) if i not in targets] + list(DEFER)
    verify_schedule(order,requires)
    return dict(catalogue_sha256=CATALOG_SHA,first=568,last=1128,source_files=len(order),
                deferred_orders=list(DEFER),deferred_units=list(DEFERRED),after_order=1128,
                forward_references=future,ordinary_heads=len(heads)-1,inductive_heads=1,
                immediate_rows=order[:144],source_only=True,proof_acceptance=False,full_port_complete=False)


if __name__ == '__main__':
    print(json.dumps(audit(),sort_keys=True,indent=2))
