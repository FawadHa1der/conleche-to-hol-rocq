#!/usr/bin/env python3
"""Development-only specialization into plain source. Auditor never runs this."""
from pathlib import Path
import ast,hashlib,re
ROOT=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
path=ROOT/'review_rocq_extension_v3.py';source=path.read_text()
assert hashlib.sha256(path.read_bytes()).hexdigest()=='35c6196546c0394ee37eb7136a9f73b9d28b31b411d77eb90c2d5aa242778281'
start=source.index('def verify_completed_extension(');end=source.index('\ndef main():',start)
function=source[start:end]
function,count=re.subn(r'def verify_completed_extension\([\s\S]+?\):',
 'def verify_completed_main_extension(result_path, expected_result_sha256, expected_identity_sha256,\n                                    expected_request_sha256, prefix):',function,count=1)
assert count==1
a=function.index("    driver = result.get('driver_sha256')");b=function.index("    if result.get('status')",a)
function=function[:a]+'''    driver = result.get('driver_sha256')
    if driver != PRODUCER_SHA or result_path.name != 'main-partial-extension-result.json':
        fail('unsupported Main result filename or frozen driver')
    if result.get('schema') != 'rocq_main_partial_extension_result_v1' or identity.get('schema') != 'rocq_main_partial_extension_identity_v1':
        fail('unsupported Main result/identity schema')
    status = 'partial_origin_extension_recursive_kernel_check_passed'
'''+function[b:]
function=function.replace('validate_request(request, is_partial, build, prefix, audit)','validate_request(request, build, prefix, audit)')
function=function.replace('    launch = check_launch(audit, launch_plan, expected_launch_plan_sha256, is_partial, request, identity)\n','')
for old,new in [("CLOUD / 'rocq_extend_partial_v3.py'","CLOUD / 'rocq_extend_main_partial.py'"),
 ("'rocq_partial_extension_identity_v3'","'rocq_main_partial_extension_identity_v1'"),
 ("'rocq_partial_extension_result_v3'","'rocq_main_partial_extension_result_v1'"),
 ("'rocq_completed_extension_readonly_review_v3'","'rocq_main_completed_extension_readonly_review_v1'"),
 ("'fresh partial-origin extension execution only; independent source/correspondence acceptance required'", "'fresh Main partial-origin extension execution only; independent source/correspondence acceptance required'"),
 ("'request_sha256': expected_request_sha256, 'launch_plan': launch","'request_sha256': expected_request_sha256")]:function=function.replace(old,new)
class PartialOnly(ast.NodeTransformer):
 def visit_Name(self,node):
  return ast.copy_location(ast.Constant(True),node) if node.id=='is_partial' else node
 def visit_If(self,node):
  node=self.generic_visit(node)
  if isinstance(node.test,ast.Constant) and node.test.value is True:return node.body
  return node
 def visit_IfExp(self,node):
  node=self.generic_visit(node)
  if isinstance(node.test,ast.Constant) and node.test.value is True:return node.body
  return node
 def visit_FunctionDef(self,node):
  node=self.generic_visit(node)
  for index, statement in enumerate(node.body):
   if isinstance(statement,ast.Return):
    node.body=node.body[:index+1];break
  return node
module=PartialOnly().visit(ast.parse(function));ast.fix_missing_locations(module)
function=ast.unparse(module)+'\n'
formatted=re.sub(r", (?='[a-z_][a-z0-9_]*':)", ',\n        ', function)
assert ast.dump(ast.parse(formatted))==ast.dump(ast.parse(function))
function=formatted
assert 'is_partial' not in function and 'launch_plan' not in function
header='''#!/usr/bin/env python3
"""Read-only completed Main partial-extension evidence auditor, producer 1b44 only.

Reuses pinned 35c pure evidence/alias/receipt helpers without changing that
verifier or its dispatcher. Never executes proof commands, copies, or locks.
"""
import sys
sys.dont_write_bytecode = True
import argparse
import hashlib
import json
import math
from pathlib import Path

CLOUD = Path(__file__).resolve().parent
IMPORTS = {
    'review_rocq_extension_v3.py': '35c6196546c0394ee37eb7136a9f73b9d28b31b411d77eb90c2d5aa242778281',
    'rocq_extend_main_partial.py': '1b44c32cb467adc288cc06d108c9eb6cc33251a1c5f862f091884d71f2a88ad2',
}
PRODUCER_SHA = IMPORTS['rocq_extend_main_partial.py']
def fail(message):
    raise RuntimeError(message)
def sha(path):
    with Path(path).open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()
SELF_SHA = sha(__file__)
for name, digest in IMPORTS.items():
    if sha(CLOUD / name) != digest:
        fail('pinned Main auditor import changed: ' + name)
import review_rocq_extension_v3 as reviewed
import rocq_extend_main_partial as partial
PINNED = {**reviewed.PINNED, **IMPORTS}
full, ROOT, GIB = reviewed.full, reviewed.ROOT, reviewed.GIB
Audit, anchor, false_flags, path_arg = reviewed.Audit, reviewed.anchor, reviewed.false_flags, reviewed.path_arg
strict_json, policy, check_receipt = reviewed.strict_json, reviewed.policy, reviewed.check_receipt
snapshot_index, inherited_policies = reviewed.snapshot_index, reviewed.inherited_policies

def code_guard():
    if sha(__file__) != SELF_SHA:
        fail('Main completed auditor source changed')
    for name, digest in PINNED.items():
        if sha(CLOUD / name) != digest:
            fail('pinned Main auditor helper changed: ' + name)
    reviewed.code_guard()
    partial.code_guard()
code_guard()

def validate_request(request, build, prefix, audit):
    if type(request) is not dict or set(request) != reviewed.PARTIAL_KEYS:
        fail('unexpected Main request fields or unsupported resume/options')
    for key in reviewed.NUMERIC:
        value = request[key]
        if type(value) not in (int, float) or not math.isfinite(value) or value <= 0:
            fail('invalid Main request resource number: ' + key)
    if type(request['source_root']) is not list:
        fail('source roots must be an explicit list')
    for value in request['source_root']:
        path_arg(value, audit)
    for key in reviewed.PATHS & set(request):
        path_arg(request[key], audit)
    for key in request:
        if key.endswith('_sha256'):
            anchor(request[key])
    if path_arg(request['build']) != build or path_arg(request['prefix']) != prefix:
        fail('request build/prefix differs from selected Main result')
    if any(request[key] != value for key, value in partial.PROFILE.items()):
        fail('Main request fixed profile differs')
    if request['resource_contract'] != partial.resource_contract():
        fail('Main resource contract differs')

'''
main='''
def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('result', 'prefix'):
        parser.add_argument('--' + name, type=Path, required=True)
    for name in ('result-sha256', 'identity-sha256', 'request-sha256'):
        parser.add_argument('--' + name, required=True)
    args = parser.parse_args()
    report = verify_completed_main_extension(args.result, args.result_sha256, args.identity_sha256,
                                              args.request_sha256, args.prefix)
    print(json.dumps(report, indent=2, sort_keys=True, allow_nan=False))

if __name__ == '__main__':
    main()
'''
with (ROOT/'review_rocq_main_extension.py').open('x') as output:
 output.write(header+function+main)
print('Generated plain Main-only source; no transformation or dynamic execution occurs during audit.')
