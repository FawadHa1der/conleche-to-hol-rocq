"""Exclusive freeze of source-only serial recipe review; no original artifact access."""
from pathlib import Path
import ast
import difflib
import hashlib
import json
import stat

R=Path('/workspace/conleche-to-hol-rocq');C='verification/cloud/'
D=C+'evidence/name-promotion-f8-f9-serial-independent-v1/'
A=C+'evidence/name-promotion-f8-f9-serial-source-v1/'
PINS={}
def read(path,sha=None,size=None):
    assert path.startswith(('rocq/','verification/')) and str(Path(path))==path and '..' not in Path(path).parts
    assert Path(path).name!='.env' and Path(path).suffix!='.env'
    p=R/path;assert p.resolve()==p
    ident=lambda s:(s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns)
    s=p.lstat();assert stat.S_ISREG(s.st_mode) and s.st_nlink==1
    raw=p.read_bytes();assert ident(p.lstat())==ident(s)
    row={'path':path,'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}
    if sha is not None:assert row['sha256']==sha,path
    if size is not None:assert len(raw)==size,path
    if path in PINS:assert PINS[path]==row
    PINS[path]=row;return raw
def doc(path,sha=None):return json.loads(read(path,sha))
def write(path,data):
    with(R/path).open('x')as f:json.dump(data,f,indent=2,sort_keys=True,allow_nan=False);f.write('\n')
    read(path);return PINS[path]

for row in doc(D+'retained-input-pins-v1.json')['files']:read(row['path'],row['sha256'],row['bytes'])
for name in ['review_recipe.py','review-results-v1.json','exact-check-collection-v1.json','freeze_review.py']:read(D+name)
checks=doc(D+'review-results-v1.json')
assert (checks['independent_groups'],checks['positive'],checks['refusal'],checks['author_pure_groups_reproduced'])==(84,19,65,20)
assert checks['source_modules']==899 and checks['import_edges']==9082 and checks['original583_candidates']==577 and checks['fresh322']==322
assert checks['denied_operations']==[] and checks['actual_anchors_null']==22
assert doc(D+'exact-check-collection-v1.json')['result']['exit_code']==0
recipe_path=C+'name-promotion-f8-f9-serial-source-recipe-v1.json'
recipe=doc(recipe_path,'dac6a90618a1cbb5757f5d068d5b1cbb5a6627a45bc3051a1a7e302b03719de0')
read(A+'manifest.json','9e20e999e52ab335a47d58889349749fe37bd7e8f64d0fe1306b62003861b928')
read(A+'freeze.json','981b18269f67f61d8086c84eee85eaa45f70bf9a18793a112bf7794a38ea8ce3')
read(C+'evidence/name-promotion-f8-f9-serial-source-terminal-v1.json','627bcd10f948d9363f0b62e3496e41b243981b347ce71137d0363ab32048da2e')
assert all(value is None for value in recipe['prerequisites']['actual_anchors'].values())
assert doc(A+'source-history.json')['failed_read_only_lookup']['tool_result']['exit_code']==2
old=read(A+'initial-draft/prepare_source.py');new=read(A+'prepare_source.py')
write(D+'preserved-draft-delta-v1.json',{'diff':list(difflib.unified_diff(old.decode().splitlines(),new.decode().splitlines(),
 fromfile='initial preparer draft',tofile='frozen preparer')),'source_only':True,'proof_acceptance':False,'full_port_complete':False})
selections={
 'rocq_extend.py':['validate_plan','verify_origin','select_reuse'],
 'rocq_extend_partial_v3.py':['runner_policy','compile_policy','resource_contract','verify_origin','verify_modules','main'],
 'rocq_partial.py':['verify_compiled_prefix','verify_certificate'],
 'review_rocq_extension_v3.py':['strict_json','false_flags','validate_request','parse_launch_argv','check_launch','valid_policy','check_receipt','verify_completed_extension'],
 'linux_job.py':['memory_sample']}
anchors=[]
for basename,names in selections.items():
    path=C+basename;raw=read(path);lines=raw.splitlines(keepends=True)
    defs={n.name:n for n in ast.parse(raw).body if isinstance(n,ast.FunctionDef)}
    for name in names:
        n=defs[name];anchors.append({'path':path,'name':name,'first_line':n.lineno,'last_line':n.end_lineno,'owner':PINS[path],
          'span_sha256':hashlib.sha256(b''.join(lines[n.lineno-1:n.end_lineno])).hexdigest()})
anchor_ref=write(D+'owner-anchors-v1.json',{'anchors':anchors,'source_only':True,'proof_acceptance':False,'full_port_complete':False})
md_path=C+'NAME_PROMOTION_F8_F9_SERIAL_INDEPENDENT_SOURCE_REVIEW_V1.md';read(md_path)
report_path=C+'name-promotion-f8-f9-serial-independent-source-review-v1.json'
report={'schema':'name_promotion_f8_f9_serial_independent_source_review_v1','source_only':True,'source_review_passed':True,
 'blocking_source_findings':[],'accepted_scope':'inert 899-module recipe and metadata only; no operational outer or launch authority',
 'recipe':PINS[recipe_path],'author_manifest':PINS[A+'manifest.json'],'author_freeze':PINS[A+'freeze.json'],
 'narrative':PINS[md_path],'checks':checks,'owner_anchors':anchor_ref,
 'all_frozen_author_and_retained_source_bytes_unchanged':True,'prior694_source_hashes_and_imports_unchanged':True,
 'source_module_count':899,'provisional_import_edges':9082,'additional_rows':205,
 'original_partial583_metadata_candidates':577,'required_fresh_compiles':322,'omitted_original_rows':6,
 'fresh_policy_counts':{'1073741824/45':3,'4294967296/300':319},
 'complete_source_pins_and_exact_request_reconstructed':True,'frozen_producer_and_auditor_unchanged':True,
 'dependency_and_full_recursive_kernel_semantics_preserved_in_source':True,
 'original_compilation_copy_runtime_and_partial_kernel_lineage_reverification_required':True,
 'completed_or_failed_extension_origin_reuse_permitted':False,'prospective694_used_only_as_prerequisite':True,
 'existing694_outer_is_valid899_launcher':False,'new899_outer_required':True,
 'fresh_python_original583_toolchain_resources_disk_absence_and_root_admission_required':True,
 'actual_anchors_all_null':True,'null_actual_anchor_count':22,
 'new_job_memory_time_or_disk_feasibility_proven':False,'historical_inventory_is_current_observation':False,
 'four_F7_snapshots_authenticate_current_generated_lookup':False,'source_closure_is_authoritative_coqdep':False,
 'author_pure_groups_reproduced':20,'independent_groups':84,'positive_groups':19,'refusal_groups':65,
 'retained_author_readonly_lookup_failures':1,'reviewer_failed_attempts':0,'new_operational_code_added':False,
 'root_source_acceptance':False,'compiler_launch_authorized':False,'execution_authorization':False,
 'compiler_kernel_coqdep_or_operational_launcher_executed':False,
 'original_artifact_provider_toolchain_environment_process_resource_archive_lock_or_Git_access':False,
 'proof_acceptance':False,'runtime_acceptance':False,'resource_acceptance':False,'full_port_complete':False,
 'limits':['Source/data review and synthetic checks do not authorize an actual launch.',
           'The origin candidate count is metadata-derived and must be authenticated from current original artifacts by the frozen producer.',
           'Auditor path parsing used a lexical stub, not current filesystem identity validation.',
           'Actual694 prerequisite acceptance, external899 outer, complete terminal/auditor evidence and independent/root acceptance remain open.',
           'No899 resource feasibility, current toolchain identity, generated lookup or whole-program correspondence is established.']}
report_ref=write(report_path,report)
for path,row in list(PINS.items()):read(path,row['sha256'],row['bytes'])
members=[PINS[p]for p in sorted(PINS)]
manifest_ref=write(D+'manifest.json',{'schema':'f8_f9_serial_independent_source_manifest_v1','files':members,'file_count':len(members),
 'file_bytes':sum(r['bytes']for r in members),'source_only':True,'proof_acceptance':False,'full_port_complete':False})
freeze_ref=write(D+'freeze.json',{'schema':'f8_f9_serial_independent_source_freeze_v1','report':report_ref,'manifest':manifest_ref,
 'frozen_members':len(members),'source_review_passed':True,'source_only':True,'terminal_collection_is_separate':True,
 'compiler_launch_authorized':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'report':report_ref,'manifest':manifest_ref,'freeze':freeze_ref,'frozen_members':len(members),
 'source_only':True,'full_port_complete':False},sort_keys=True))
