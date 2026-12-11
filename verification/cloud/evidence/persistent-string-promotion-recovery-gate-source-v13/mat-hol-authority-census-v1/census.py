"""Enumerate exact MAT7 historical HOL map authorities from bounded metadata."""
import ast
import hashlib
import json
from pathlib import Path

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'
H = Path(__file__).parent
checked = {}
def digest(raw): return hashlib.sha256(raw).hexdigest()
def read(path, expected=None):
    path = Path(path)
    assert path.is_relative_to(C) and path.resolve(strict=True) == path and path.stat().st_size <= 16 * 2**20
    raw = path.read_bytes(); sha = digest(raw)
    assert expected is None or sha == expected, str(path)
    checked[str(path)] = sha
    return raw
def document(ref): return json.loads(read(ref['path'], ref['sha256']))
def canon(value): return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=True, allow_nan=False).encode()
mat = E / 'persistent-string-promotion-boundary-builder-source-v7/materialize_boundary.py'
tree = ast.parse(read(mat, '428479310665bb196248277517a1f689094603b645132fd2056188c3db226f2d'))
sources = ast.literal_eval(next(n.value for n in tree.body if isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'SOURCES' for t in n.targets)))
def source_ref(name):
    path, sha = sources[name]
    return {'path': path, 'sha256': sha}
whole_refs = {
    str(E / 'hol-completed-audit-failure-preserved-v1/whole-failed-audit-generation.tar.gz'): '3e62f0f380a44b589d97eaeda668bc93a43680ea64d670eb77d7d5ddd169aa05',
    str(E / 'hol-remaining100-success-preserved-v1/whole-successful-producer-and-auditor.tar.gz'): 'd15b190d7c044fce204a8f98098e54c5a2d188a3f89912294ac73a829f993308',
}
history_ref = {'path': str(E / 'persistent-string-promotion-boundary-bindings-v7/post-disposition-history.json'),
               'sha256': 'a7e86a942bd95309e02c330f6e582288865d738ddcb340b30abd840887b01dab'}
history = document(history_ref)
rows = []
def record(tag, authority, field, values):
    assert type(values) is dict and all(type(p) is str and type(h) is str and len(h) == 64 for p, h in values.items())
    represented = {p: h for p, h in values.items() if p in whole_refs}
    assert all(whole_refs[p] == h for p, h in represented.items())
    rows.append({'operation_tag': tag, 'source_ref': authority, 'field': field,
                 'logical_map_count': len(values), 'logical_map_canonical_sha256': digest(canon(values)),
                 'represented_refs': represented})

outcomes = {}
for sid in (72360, 87689):
    job = next(j for j in history['jobs'] if j['session_id'] == sid)
    outcomes[sid] = document(job['outcome'])
    authority = outcomes[sid]['root_disposition']
    activation = document(authority)
    tag = 'mat.preserved_archive_job.activation_checked' if sid == 72360 else 'mat.portable_decoder_job.activation_checked'
    record(tag, authority, 'checked_files', activation['checked_files'])
for name, tag in [('portable_source_root', 'mat.portable_source_reviews.root_checked'),
                  ('portable_source_peer', 'mat.portable_source_reviews.peer_checked_read_only'),
                  ('precommand_failure_controls', 'mat.precommand_failure.whitelist_checked')]:
    authority = source_ref(name); value = document(authority)
    record(tag, authority, 'checked_files', value['checked_files'])
authority = outcomes[87689]['recipe']; recipe = document(authority)
record('mat.portable_decoder_job.recipe_inputs', authority, 'exact_input_sha256', recipe['exact_input_sha256'])
read(Path(__file__))
report = {'schema': 'promotion_v13_mat_hol_authority_census_v1',
          'baseline_materializer': {'path': str(mat), 'sha256': checked[str(mat)]},
          'selected_history': history_ref,
          'canonical_map_encoding': 'json.dumps(sort_keys=True,separators=(comma,colon),ensure_ascii=True,allow_nan=False).encode(); no trailing newline',
          'maps': rows, 'checked_source_metadata': checked,
          'archive_bytes': 'The fresh binding must select the existing exact parts representation. The unchanged MAT7 archive_bytes parts branch requires whole absent from physical pins and hashes all exact ordered48MiB parts. It needs no whole_file substitution.',
          'peer_map_note': 'portable_source_reviews reads and checks the peer metadata, but directly maps only the root checked_files; peer_checked_read_only is diagnostic, not an additional replay callsite.',
          'native_or_archive_payloads_read': False, 'actual_replay_performed': False,
          'source_clearance': False, 'execution_authorization': False,
          'proof_acceptance': False, 'full_port_complete': False}
raw = (json.dumps(report, indent=2, sort_keys=True, allow_nan=False) + '\n').encode()
out = H / 'census.json'
with out.open('xb') as f: f.write(raw)
print(json.dumps({'path': str(out), 'sha256': digest(raw), 'maps': [{k:r[k] for k in ('operation_tag','logical_map_count','represented_refs')} for r in rows]}, sort_keys=True))
