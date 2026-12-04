#!/usr/bin/env python3
"""Source-only assembly from pinned reviewed predicates; does not import them."""
import ast
import hashlib
import json
from pathlib import Path

C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
SOURCE=C/'evidence/launch-hol-remaining100-actual-v6.py'
SNAPSHOT=C/'hol_remaining100_snapshot_v2.py'
FRAGMENT=C/'evidence/prefix1713-preparation-outer-v3-new-functions.py'
OUT=C/'evidence/launch-prefix1713-preparation-actual-v3.py'
PINS={SOURCE:'e16ad264c9e9fc517bc2f2fb0da75bec5c84b7b12e38595a08296be0cd9a39e8',
      SNAPSHOT:'33f8e49a9fa0b7e3e96d9e05004236a213bf418c6bcf3a8879bc64ec384a35aa'}
inherited=['require','integer','utc','timestamp','fresh','save','GroupScanRefusal','parse_fresh_proc_stat',
           'scan_groups','parse_proc_stat','validate_leader','validate_absence','prefix_timestamp',
           'false_flags','leader_union','exact_leaders','descriptor','canonical_gate_path']
blocks=[];asts={}
for source,names in [(SNAPSHOT,['strict_json_loads','same_json']),(SOURCE,inherited)]:
    data=source.read_bytes();assert hashlib.sha256(data).hexdigest()==PINS[source]
    text=data.decode();tree=ast.parse(text)
    selected={n.name:n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))and n.name in names}
    assert set(selected)==set(names)
    for name in names:
        node=selected[name];blocks.append(ast.get_source_segment(text,node))
        asts[name]=hashlib.sha256(ast.dump(node,include_attributes=False).encode()).hexdigest()
header='''"""Root-gated one-shot preparation of the frozen prefix1713 V3 recipe.

No execution on import. Requires an external exact-buffer preimport guard.
This wrapper does not execute dependency, compiler or kernel commands itself.
"""
import argparse
import datetime
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import traceback
import types

ROOT=Path('/workspace/conleche-to-hol-rocq')
CLOUD=ROOT/'verification/cloud'
PLAN=CLOUD/'failed-main-prefix1713-preparation-launch-candidate-v3.json'
PLAN_SHA='fc0a88924b5a3b0a0df8e4e660df63f45067ce9cd252982b87a80183b8a514a0'
ROOT_RECIPE_REVIEW=CLOUD/'failed-main-prefix1713-root-launch-candidate-review-v3.json'
ROOT_RECIPE_REVIEW_SHA='882da03661aa844dee01f505d431983890f48330fe40f5d242bfe1252f8cdb47'
OUT=CLOUD/'evidence/failed-main-prefix1713-preparation-actual-v3'
BUILD=Path('/workspace/.proof-native/worker-count-decision-prefix1713-v3')
EVIDENCE=Path('/workspace/.proof-native/worker-count-decision-prefix1713-prepare-v3-evidence')
LOG=Path('/workspace/.proof-native/cloud-bootstrap/main-prefix1713-prepare-v3.log')
GIB=1024**3
RUNNER_SHA='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'
HELPER_PINS={'linux_job.py':RUNNER_SHA,
             'hol_remaining100_snapshot_v2.py':'33f8e49a9fa0b7e3e96d9e05004236a213bf418c6bcf3a8879bc64ec384a35aa'}
'''
fragment=FRAGMENT.read_text();tree=ast.parse(fragment)
fragment='\n\n'.join(ast.get_source_segment(fragment,n)for n in tree.body if not(isinstance(n,ast.Expr)and isinstance(n.value,ast.Constant)and isinstance(n.value.value,str)))
content=header+'\n\n'+'\n\n'.join(blocks)+'\n\n'+fragment+'\n'
ast.parse(content)
with OUT.open('x')as stream:stream.write(content)
record={'schema':'prefix1713_preparation_outer_v3_source_assembly_v1',
    'source_pins':{str(p):h for p,h in PINS.items()},'fragment_sha256':hashlib.sha256(FRAGMENT.read_bytes()).hexdigest(),
    'inherited_exact_ast_sha256':asts,'launcher_sha256':hashlib.sha256(OUT.read_bytes()).hexdigest(),
    'actual_import_or_execution':False,'proof_acceptance':False,'full_port_complete':False}
p=C/'evidence/prefix1713-preparation-outer-v3-assembly.json'
with p.open('x')as stream:json.dump(record,stream,sort_keys=True,indent=2);stream.write('\n')
print(json.dumps({'launcher':str(OUT),'sha256':record['launcher_sha256'],'inherited_definitions':len(asts)}))
