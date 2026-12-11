"""Bind the reviewed-shape inert issuer source into the complete finite packet."""
import ast
import hashlib
import json
from pathlib import Path

H = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-source-v7')
raw = (H / 'freeze-source.py').read_bytes()
assert hashlib.sha256(raw).hexdigest() == '7ba5a349cd089174f1d9e1daeaf761de4a314b4e16c896b4b7cb9559dedb20bb'
with (H / 'freeze-source.before-issuer.py').open('xb') as stream:
    stream.write(raw)
source = raw.decode()
changes = {
    "    acceptance = doc(H / 'acceptance/source-generation.json')\n":
        "    acceptance = doc(H / 'acceptance/source-generation.json')\n    issuer = doc(H / 'issuer-generation.json')\n",
    'for record in (generation, acceptance):': 'for record in (generation, acceptance, issuer):',
    "    params = byref(generation['parameters'])\n":
        "    issuer_conservation = byref(issuer['conservation'])\n"
        "    need(issuer_conservation['literal_count'] == 5 and len(issuer_conservation['unchanged_functions']) == 2\n"
        "         and issuer_conservation['all_function_bytes_and_AST_unchanged'] is True\n"
        "         and issuer_conservation['all_other_AST_unchanged'] is True\n"
        "         and issuer_conservation['resource_and_dispatch_logic_unchanged'] is True, 'issuer conservation')\n"
        "    need(issuer['request_issued'] is False, 'issuer source is inert')\n"
        "    for value in (issuer['source'], issuer['baseline']):\n"
        "        read(value['path'], value['sha256'])\n"
        "    params = byref(generation['parameters'])\n",
    '    for name in names:\n':
        "    names += ('derive-issuer.py', 'issuer-generation-dispatch.json', 'bind-issuer-to-freezer.py',\n"
        "              'freezer-issuer-binding.json', 'freezer-issuer-binding-dispatch.json', 'freeze-source.before-issuer.py')\n"
        '    for name in names:\n',
    "'manifest': manifest, 'source': generation['source'], 'acceptance_helper': acceptance['candidate'],":
        "'manifest': manifest, 'source': generation['source'], 'acceptance_helper': acceptance['candidate'], 'request_issuer': issuer['source'],",
    "'acceptance_helper': acceptance['candidate'], 'acceptance_contract': acceptance['contract'],":
        "'acceptance_helper': acceptance['candidate'], 'acceptance_contract': acceptance['contract'], 'request_issuer': issuer['source'],",
    "'source_control_files': len(pins)": "'source_control_files': len(pins), 'request_issuer': issuer['source']",
}
for before, after in changes.items():
    assert source.count(before) == 1, before
    source = source.replace(before, after)
ast.parse(source)
newraw = source.encode()
with (H / 'freeze-source.py').open('wb') as stream:
    stream.write(newraw)
record = {
    'schema': 'persistent_string_promotion_capture_v7_freezer_issuer_binding_v1',
    'preserved_prior_source': {'path': str(H / 'freeze-source.before-issuer.py'), 'sha256': hashlib.sha256(raw).hexdigest()},
    'complete_freezer_source': {'path': str(H / 'freeze-source.py'), 'sha256': hashlib.sha256(newraw).hexdigest()},
    'exact_insertions': changes, 'source_packet_frozen': False, 'issuer_invoked': False,
    'actual_capture_or_acceptance_executed': False, 'proof_acceptance': False, 'full_port_complete': False,
}
with (H / 'freezer-issuer-binding.json').open('xb') as stream:
    stream.write((json.dumps(record, indent=2, sort_keys=True) + '\n').encode())
print(json.dumps({'freezer_source': record['complete_freezer_source'], 'freezer_invoked': False}, sort_keys=True))
