"""Repository-only source design assembly; no workflow/stager/probe implementation.

Checks and reparses plain retained source bytes. It cannot start a process,
acquire a lock, access a network, or read an upstream/tool/build tree. Outputs
are exclusive source-design records, not actual native phase evidence.
"""
import contextlib
import dataclasses
import fcntl
import hashlib
import io
import json
import os
from pathlib import Path
import socket
import stat
import subprocess
import sys
import types
from unittest.mock import patch

C = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
OUT = C/'evidence/native-explicit-target-workflow-design-v1'
CENSUS = C/'evidence/native-explicit-header-census-v1'
PINS = {
 'native-challenge-scope-root-design-direction-v1.json':'9e97afd464413ebc71a505ac117c8106212501910d1029521033bd5a7c94bbfe',
 'native-challenge-scope-independent-design-review-v1.json':'a4257073c5037ff3bcfbc63612ec6cd03df75110c4cf9796c18efc08df0975b9',
 'native-tool-observer-root-design-review-v2.json':'636f9dfbb2fa825cb9f1be654a83d79299b692671400495e290e07acb5c3c68a',
 'native-tool-observer-interface-design-v2.json':'ae7c9e204643ac320699723b24ee067d1333dc84f1b79e74974cd32f7cb0cc8a',
 'native-helper-build-worker-design-v1.json':'561c369d9c4e6aa46448d769c934566678dafb3ed031178febd74bb8aa342d43',
 'native_helper_artifact_contract_v2.py':'18bfac8d55c5d6bcacc35a387d743f16f82f7c84addf5a4995002d4fee081133',
 'native_helper_semantics_core_v2.py':'072ce3a995bcf0052df53a2e155a6cee70242ce0609eb04084cec14a1f1b108b',
 'native_helper_setup_trace_semantics_v3.py':'323b319f03907060fdc0c64ab4026d25c8ec7bd0265d30b8cacc58c2bb7160d4',
 'native_helper_context_resolution_v1.py':'9cff444b94d77333f00a90c98e2c7f4a0358ce8679a6367f3a9150b63f1f485e',
 'native-explicit-header-census-source-v1.json':'eda304053b833502aa4af48fc9aa75fdf6b1497ca1f1066c2ca1dd502d476e93',
 'NATIVE_EXPLICIT_HEADER_CENSUS_SOURCE_V1.md':'6af5e0ae1e47bdc32aa6e38488e62c1eb33710e9a5882dfc6c453393e0a8d4f6',
 'evidence/native-explicit-header-census-v1-completion.json':'cd7134aa6edf0fd04792e95b273b1c79941520df3cf1fb4e1123e693432bbb16',
 'evidence/native-explicit-header-census-v1/result.json':'d639f851eb8bfd00e860912eb0233cb31864372c727b2f38bed26f469c75725c',
 'evidence/native-explicit-header-census-v1/manifest.json':'279e3e6b81022dfcb16046ac5a1024123ff0617429c74032ce9cd2b110652eb1',
 'evidence/native-explicit-header-census-v1/header-census.json':'e4cc6322427f86d1f3afe107db43c192c238a24fffdc072c59ba13a40356cf3c',
 'evidence/native-explicit-header-census-v1/workspace-summary.json':'147aa3045487a44bb63ff0085bbd6d7509ca14c77518b5d96623af5f61911c4d',
 'evidence/native-challenge-scope-source-v1/analysis.json':'eb7567433d18ab2abe04dd1fffa38dff897596a1494fc4c530204f70baab9922',
 'evidence/native-challenge-scope-source-v1/cross-workspace-comparison.json':'d4b4dff0f469a3da05dc2e5f01cbd6f50397c95f94bcdcf8c46be65ee68c3e19',
 'evidence/native-staging-v1/con-leche-source-inventory.json':'f088528b30af5e866ad998f6f78a4257b84cae267aa738c2b17aa9bf3a647c36',
 'evidence/native-staging-v1/con-agua-source-inventory.json':'fdcb61b9a5433c409e8b70871ca791206855c9e514c558bd93ec33aae3e38e1b',
}
DOCS = ['NATIVE_EXPLICIT_TARGET_WORKFLOW_DESIGN_V1.md',
 'NATIVE_TOOL_OBSERVER_INTERFACE_V2.md','NATIVE_HELPER_BUILD_WORKER_DESIGN_V1.md',
 'NATIVE_HELPER_ARTIFACT_CONTRACT_V1.md','NATIVE_HELPER_ARTIFACT_CONTRACT_V2.md',
 'NATIVE_HELPER_CONTEXT_RESOLUTION_V1.md','NATIVE_HELPER_SETUP_TRACE_SEMANTICS_V3.md',
 'NATIVE_HELPER_SOURCE_STAGE_V1.md','NATIVE_CHALLENGE_SCOPE_INDEPENDENT_DESIGN_REVIEW_V1.md']
READS={}
FORBIDDEN=[]

def require(ok, message):
    if not ok: raise ValueError(message)

def sha(raw): return hashlib.sha256(raw).hexdigest()

def strict(raw):
    def pairs(items):
        out={}
        for k,v in items:
            require(k not in out,'duplicate JSON key')
            out[k]=v
        return out
    def constant(value): raise ValueError('nonfinite '+value)
    return json.loads(raw,object_pairs_hook=pairs,parse_constant=constant)

def ident(path):
    s=path.lstat()
    require(stat.S_ISREG(s.st_mode) and s.st_nlink==1,'nonprivate regular input')
    return [s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns]

def read(path, expected=None):
    require(path.is_relative_to(C) and path.resolve(strict=True)==path,'repository lexical input only')
    before=ident(path); raw=path.read_bytes(); require(ident(path)==before,'input changed during read')
    digest=sha(raw)
    require(expected is None or digest==expected,'input digest differs: '+str(path))
    row={'sha256':digest,'bytes':len(raw),'identity':before}
    require(str(path) not in READS or READS[str(path)]==row,'input changed between reads')
    READS[str(path)]=row
    return raw

def deny(name):
    def call(*a,**kw):
        FORBIDDEN.append(name)
        raise RuntimeError('forbidden design operation '+name)
    return call

@contextlib.contextmanager
def guards(files=False):
    names=['subprocess.Popen','subprocess.run','subprocess.check_call','subprocess.check_output',
      'subprocess.call','os.system','os.fork','os.posix_spawn','os.kill','os.killpg',
      'fcntl.flock','fcntl.lockf','socket.socket','socket.create_connection']
    if files:names+=['builtins.open','io.open','os.open','os.stat','os.lstat','os.listdir',
      'os.scandir','os.walk','os.mkdir','os.makedirs','os.unlink','os.readlink']
    with contextlib.ExitStack() as stack:
        for name in names:stack.enter_context(patch(name,side_effect=deny(name)))
        yield

def save(path, raw):
    with path.open('xb') as f:
        f.write(raw);f.flush();os.fsync(f.fileno())
    path.chmod(0o444)

def jsonsave(path,value):save(path,(json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode())

def closure(graph,roots):
    visited=set();active=set();external=set()
    def visit(name):
        if name not in graph:external.add(name);return
        require(name not in active,'cyclic source graph')
        if name in visited:return
        active.add(name)
        for dep in graph[name]['imports']:visit(dep)
        active.remove(name);visited.add(name)
    for name in roots:visit(name)
    return sorted(visited),sorted(external)

def run():
    own=Path(__file__).resolve(strict=True); own_bytes=read(own)
    buffers={name:read(C/name,digest) for name,digest in PINS.items()}
    docs={name:read(C/name) for name in DOCS}
    header=strict(buffers['evidence/native-explicit-header-census-v1/header-census.json'])
    cap=strict(buffers['evidence/native-explicit-header-census-v1/result.json'])
    manifest=strict(buffers['evidence/native-explicit-header-census-v1/manifest.json'])
    analysis=strict(buffers['evidence/native-challenge-scope-source-v1/analysis.json'])
    old=strict(buffers['native-helper-build-worker-design-v1.json'])
    require(cap['source_files']==3209 and cap['Lean_headers']==3207 and cap['unsupported_headers']==0,'census incomplete')
    require(header['complete_supported_header_coverage'] is True and not header['literal_Challenge_imports'],'census refusal')
    # All core-census members are ordinary retained repository bytes, not an archive.
    for name,row in manifest['files'].items():
        require(not name.startswith('/') and '..' not in Path(name).parts,'census member path')
        raw=read(CENSUS/name,row['sha256']);require(len(raw)==row['bytes'],'census size mismatch')
    actual={str(p.relative_to(CENSUS)) for p in CENSUS.rglob('*') if p.is_file()}
    require(actual==set(manifest['files'])|{'manifest.json'},'census exact membership')
    require(not any(p.is_symlink() for p in CENSUS.rglob('*')),'census alias')
    rowmap={(r['project'],r['source_relative']):r for r in header['rows']}
    require(len(rowmap)==3209,'duplicate census source')
    modules=[]
    for label,name in [('catalog','native_helper_artifact_contract_v2.py'),('header','native_helper_semantics_core_v2.py')]:
        m=types.ModuleType('explicit_design_'+label);sys.modules[m.__name__]=m
        with guards(True):exec(compile(buffers[name],str(C/name),'exec'),m.__dict__)
        modules.append(m)
    catalog,selected=modules
    packages={}
    for key,dirname,count in [('conleche','con-leche',915),('conagua','con-agua',2292)]:
        inv=strict(buffers[f'evidence/native-staging-v1/{dirname}-source-inventory.json'])
        sources={name:read(CENSUS/rowmap[key,name]['snapshot_relative'],digest) for name,digest in inv.items() if name.endswith('.lean')}
        require(len(sources)==count,'source membership count')
        cfg=read(CENSUS/rowmap[key,'lakefile.toml']['snapshot_relative'],inv['lakefile.toml'])
        packages[key]={'root':'SOURCE/'+dirname,'config':cfg,'inventory':inv,'sources':sources}
    output={};checked_headers=0
    with guards(True):
        for key,version in [('conleche','4.35.0'),('conagua','4.37.0-nightly-2026-10-20')]:
            model=catalog.Catalog(version,{key:packages[key]},[])
            for name,raw in packages[key]['sources'].items():
                h=selected.parse_header(raw);saved=rowmap[key,name]['header']['selected']
                require({'module':h.is_module,'prelude':h.prelude,'imports':[{'name':list(i.name),'exported':i.exported,'meta':i.meta,'all':i.all} for i in h.imports]}=={k:saved[k] for k in ('module','prelude','imports')},'reparsed flagged header mismatch')
                ordinary=catalog.header(raw);require(ordinary['header_end']==rowmap[key,name]['header']['ordinary']['header_end_character'],'reparsed endpoint differs')
                checked_headers+=1
            graph={'.'.join(k[1]):{'source':v.source,'sha256':v.digest,'library':'.'.join(v.library),'imports':['.'.join(x) for x in v.imports]} for k,v in model.modules.items()}
            for t in analysis['workspaces'][key]['helper_targets']:
                if t['kind']=='executable':
                    for root in t['roots']:
                        if root not in graph:
                            path=root.replace('.','/')+'.lean';raw=packages[key]['sources'][path]
                            graph[root]={'source':path,'sha256':sha(raw),'library':None,'imports':['.'.join(x) for x in catalog.header(raw)['imports']]}
            require(graph==analysis['workspaces'][key]['module_graph'],'regenerated ownership/header graph differs')
            helper=set()
            for t in analysis['workspaces'][key]['helper_targets']:
                names,external=closure(graph,t['roots'])
                require(names==t['modules'] and external==t['unresolved_in_local_graph'],'changed target closure')
                helper.update(names)
            main,main_external=closure(graph,['ConLeche.MainTheorem'])
            union=sorted(helper|set(main));external=sorted({i for n in union for i in graph[n]['imports'] if i not in graph})
            require('ConLeche.Challenge' not in union,'Challenge reached')
            require(main==analysis['workspaces'][key]['main_theorem_local_closure']['modules'],'changed Main source closure')
            rows=[]
            for n in union:
                g=graph[n];c=rowmap[key,g['source']]
                rows.append({'module':n,**g,'snapshot_relative':c['snapshot_relative'],
                  'header_bytes_sha256':c['header']['header_bytes_sha256'],
                  'flagged_imports':c['header']['selected']['imports'],
                  'in_helper_closure':n in helper,'in_MainTheorem_closure':n in main})
            output[key]={'helper_modules':len(helper),'main_modules':len(main),'intersection':len(helper&set(main)),
              'project_source_union':len(union),'rows':rows,'unresolved_project_external_names':external,
              'current_tool_or_Kraken_resolution':False,'complete_artifact_registry':None}
    require(checked_headers==3207 and not FORBIDDEN,'source parse guard/count')
    require(output['conleche']['project_source_union']==560 and output['conagua']['project_source_union']==916,'unexpected union')
    kraken=[r for r in analysis['workspaces']['conagua']['projected_helper_rows'] if r['key'][0]=='kraken']
    require(len(kraken)==17,'historical Kraken boundary changed')
    # No callbacks or source execution follows the terminal retained-input reread.
    for path,row in list(READS.items()):read(Path(path),row['sha256'])
    require({str(p.relative_to(CENSUS)) for p in CENSUS.rglob('*') if p.is_file()}==actual,'late census member')
    require(not any(p.is_symlink() for p in CENSUS.rglob('*')),'late census alias')
    OUT.mkdir(exist_ok=False)
    ledger={'schema':'native_explicit_target_source_ledger_v1','workspaces':output,
      'historical_Kraken_projection_rows_not_recaptured':kraken,'historical_Kraken_source_count':17,
      'nightly_candidate_source_union_including_historical_Kraken':933,
      'all_project_headers_reparsed':3207,'new_artifact_registry':None,'runtime_acceptance':False,'proof_acceptance':False,'full_port_complete':False}
    jsonsave(OUT/'source-scope-ledger.json',ledger)
    nightly=list(old['phase_command_templates_not_launchable'][2]['target_names'])+['ConLeche.MainTheorem']
    mainrow=next(r for r in output['conagua']['rows'] if r['module']=='ConLeche.MainTheorem')
    targets=old['root_targets_from_frozen_transition_plan']+[{'project':'con-agua','kind':'module','target':'ConLeche.MainTheorem','source':mainrow['source'],'sha256':mainrow['sha256'],'bytes':rowmap['conagua',mainrow['source']]['source_bytes']}]
    open_gates=['expanded_singleton_context_and_facet_projection','complete_two_hypothetical_capability_registries',
      'fresh_D_independent_stage_implementation_and_audit','current_full_tool_and_external_native_provider_authentication',
      'new_expanded_nonlocal_name_vectors_and_workspace_resolution','new_observer_sources_CLI_and_two_lane_runtime_audits',
      'new_audit_source_typed_aliases_structural_axiom_records_and_compiled_trust_scope',
      'new_worker_and_completed_transition_auditors','concrete_serial_resource_and_launch_review',
      'actual_cold_builds_no_build_freshness_theorem_audits_and_final_full_guards']
    record={'schema':'native_explicit_target_workflow_design_v1','document':'NATIVE_EXPLICIT_TARGET_WORKFLOW_DESIGN_V1.md',
      'document_sha256':sha(docs['NATIVE_EXPLICIT_TARGET_WORKFLOW_DESIGN_V1.md']),
      'scope':'Source design plus complete authenticated project-header byte census; bounded milestone before expanded registry and runtime implementation.',
      'repository_input_pins':PINS,'additional_document_pins':{n:sha(b) for n,b in docs.items()},
      'source_census':{'record':'native-explicit-header-census-source-v1.json','sha256':PINS['native-explicit-header-census-source-v1.json'],
        'complete_plain_snapshots':3209,'Lean_headers':3207,'source_bytes':60307599,'unsupported_headers':0,'literal_Challenge_imports':0,
        'all_headers_reparsed_from_repository_snapshots_in_this_assembly':True},
      'source_scope_ledger':{'path':'evidence/native-explicit-target-workflow-design-v1/source-scope-ledger.json','sha256':sha((OUT/'source-scope-ledger.json').read_bytes())},
      'target_source_rows_not_execution_order':targets,'nightly_ordered_cli_target_vector':nightly,'standalone_ordered_cli_target_vector':['ConLecheTests'],
      'build_args_prefix_template':['--no-cache','--rehash','--verbose','build'],
      'freshness_args_prefix_template':['--no-cache','--no-build','--rehash','build'],
      'expected_source_commits':old['expected_source_commits'],'selected_lean_source_commits':old['selected_lean_source_commits'],
      'logical_expected_axioms_per_original_and_typed_alias':['propext','Classical.choice','Quot.sound'],
      'nightly_theorems':['ConLeche.model_exists','ConLeche.no_False_declaration'],
      'statement_source_sha256':mainrow['sha256'],'new_external_audit_source':None,
      'source_count_boundary':{'standalone_project_union':560,'nightly_project_union':916,'nightly_intersection':45,
        'historical_Kraken_rows':17,'candidate_nightly_source_union_not_complete_registry':933},
      'required_registry_row_fields':['package','key','context','facet','reasons','ordered_dependencies','producer_command_class',
        'canonical_output','literal_source_projected_path','kind','required_companions','sidecar_target','descriptor_position','input_tree_recipe','source_and_code_pins'],
      'open_gates':open_gates,'phase_order':['E0_fresh_source_stage','E1_new_observations','E2_complete_selected_registry',
        'E3_standalone_build','E4_standalone_freshness','E5_nightly_build','E6_nightly_freshness','E7_nightly_theorem_and_trust_audit','E8_terminal_scope_audit'],
      'source_projection_can_precede_runtime_but_not_select_actual_capability':True,
      'resource_proposals_only':{'stage':{'rss_gib':2,'seconds':1800},'observer_each':{'rss_gib':2,'seconds':300},
        'cold_build':{'rss_gib':16,'seconds':43200},'freshness_or_audit':{'rss_gib':8,'seconds':7200},'reserve_gib':7},
      'actual_bindings':{k:None for k in ['fresh_roots','staging_request','staging_receipt','stage_audit','tool_observations','ToolFacts',
        'LLVM_capabilities','provider_map','complete_registry','audit_source','argv','cwd','environment','resource_approval',
        'build_receipts','freshness_receipts','theorem_audit','compiled_trust_audit','terminal_audit']},
      'next_bounded_source_milestone':'Independent design/census review, then separately authorized expanded pure context/facet/provider/registry projection and exact audit-source/CLI specification.',
      'compiler_ABI_ISA_correspondence':False,'full_goal_correspondence_replacement':False,'old_D_satisfied':False,
      'old_D_modified':False,'failed_default_reclassified':False,'failed_artifact_reuse':False,'proof_acceptance':False,
      'runtime_acceptance':False,'resource_approved':False,'implementation_authorized':False,'execution_authorized':False,
      'worker_stager_probe_implemented':False,'full_port_complete':False,'independent_design_review':None,'root_design_review':None}
    record_bytes=(json.dumps(record,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
    save(C/'native-explicit-target-workflow-design-v1.json',record_bytes)
    save(OUT/'native-explicit-target-workflow-design-v1.json',record_bytes)
    save(OUT/'NATIVE_EXPLICIT_TARGET_WORKFLOW_DESIGN_V1.md',docs['NATIVE_EXPLICIT_TARGET_WORKFLOW_DESIGN_V1.md'])
    save(OUT/'prepare-design-source.py',own_bytes)
    jsonsave(OUT/'checked-repository-inputs.json',READS)
    prep={'schema':'native_explicit_design_source_preparation_v1','all_project_Lean_headers_reparsed':checked_headers,
      'all_prior_project_graph_rows_regenerated':True,'all_original_target_closures_recomputed':True,
      'complete_census_core_member_rehash':len(manifest['files']),'source_scope_counts':record['source_count_boundary'],
      'source_only':True,'current_upstream_or_tool_or_build_reads':False,'archive_or_compression':False,'native_tool_or_lock':False,
      'forbidden_calls':FORBIDDEN,'design_sha256':sha(record_bytes),'design_document_sha256':record['document_sha256'],
      'complete_artifact_registry_derived':False,'proof_acceptance':False,'full_port_complete':False}
    jsonsave(OUT/'source-preparation.json',prep)
    files={str(p.relative_to(OUT)):{'sha256':sha(p.read_bytes()),'bytes':p.stat().st_size} for p in sorted(OUT.rglob('*')) if p.is_file()}
    jsonsave(OUT/'manifest.json',{'schema':'native_explicit_design_source_manifest_v1','files':files,
      'proof_acceptance':False,'full_port_complete':False})
    print(json.dumps({'design_sha256':sha(record_bytes),'document_sha256':record['document_sha256'],
      'manifest_sha256':sha((OUT/'manifest.json').read_bytes()),'headers_reparsed':checked_headers,'complete_artifact_registry':None}))

if __name__=='__main__':
    with guards():run()
