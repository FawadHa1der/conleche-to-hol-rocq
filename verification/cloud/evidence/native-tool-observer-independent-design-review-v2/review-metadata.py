"""Independent repository source/design projection audit, not an observer implementation."""
import copy,gzip,hashlib,json,pathlib,re
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence/native-tool-observer-independent-design-review-v2';P=C/'evidence/native-tool-observer-interface-v2';checked={}
def read(p):
 p=pathlib.Path(p);p=p if p.is_absolute() else R/p
 assert p.is_relative_to(R) and '..' not in p.parts and p.suffix in {'.md','.json','.py','.lean','.log','.gz'}
 b=p.read_bytes();h=hashlib.sha256(b).hexdigest();assert str(p) not in checked or checked[str(p)]['sha256']==h;checked[str(p)]={'sha256':h,'bytes':len(b)};return b
def j(p):return json.loads(read(p))
def pin(p,w):
 b=read(p);assert hashlib.sha256(b).hexdigest()==w['sha256'];assert len(b)==w.get('bytes',len(b));return b
anchors={C/'NATIVE_TOOL_OBSERVER_INTERFACE_V2.md':'6435944506133b90efd1798e99c439409116e645e7b852a2ea9203b75cb0be76',C/'native-tool-observer-interface-design-v2.json':'ae7c9e204643ac320699723b24ee067d1333dc84f1b79e74974cd32f7cb0cc8a',P/'manifest.json':'a77caaa8edaa630974f5d3ea10e49e00dc9b2a876bc1ef487099cbdb5c2e2814',P/'source-freeze.json':'a0c45db83c9822be92b561f4f62a24b53292aa25bbd074a3b70ef07ba3887d5a',C/'native-tool-observer-independent-design-review-v1.json':'c8054091915636c04c40649bb245a969fe48892972e558bf943e2d96734f8e2a',C/'native-tool-observer-root-design-disposition-v1.json':'53a041358a286c0071202819e1ece1973a9ba73706fbfe94378b17839a2e3c22'}
for p,h in anchors.items():pin(p,{'sha256':h})
manifest=j(P/'manifest.json');freeze=j(P/'source-freeze.json');d=j(C/'native-tool-observer-interface-design-v2.json');old=j(C/'native-tool-observer-interface-design-v1.json')
for p,w in manifest['input_files'].items():pin(p,w)
for p,w in manifest['files'].items():pin(P/p,w)
for p,w in d['repository_pins'].items():pin(p,w)
for p,w in freeze.items():
 if isinstance(w,dict) and 'path' in w and 'sha256' in w:pin(w['path'],w)
root=j(C/'native-tool-observer-root-design-disposition-v1.json');assert root['design_cleared'] is False and len(root['blocking_findings'])==1
for p,h in root['checked_files'].items():pin(p,{'sha256':h})
oldmanifest=j(C/'evidence/native-tool-observer-interface-v1/manifest.json')
for p,w in oldmanifest['files'].items():pin(C/'evidence/native-tool-observer-interface-v1'/p,w)
acq=j(C/'evidence/native-tool-observer-interface-v1/source-acquisition.json');inventories={}
for p,w in acq['inventory_metadata'].items():inventories[pathlib.Path(p).name.split('-inventory')[0]]=json.loads(gzip.decompress(pin(p,w)))
sources={};counts={}
for historical_external_label,row in acq['sources'].items():
 pin(row['snapshot'],row);saved=inventories[row['project']][row['inventory_key']];assert saved['sha256']==row['sha256'] and saved['size']==row['bytes'];sources[row['snapshot']]=row;counts[row['project']]=counts.get(row['project'],0)+1
assert counts=={'conagua':27,'conleche':27}
assert len(d['source_definition_anchors'])==118 and d['source_definition_anchors'][:96]==old['source_definition_anchors']
for a in d['source_definition_anchors']:
 s=sources[a['snapshot']];assert s['source_commit']==a['commit'] and s['project']==a['project'] and s['sha256']==a['sha256'];assert a['definition'] in read(a['snapshot']).decode().splitlines()[a['line']-1]
added=['LAKE_CACHE_KEY','LAKE_CACHE_ARTIFACT_ENDPOINT','LAKE_CACHE_REVISION_ENDPOINT','LAKE_CACHE_SERVICE'];schema=d['raw_schema'];names=schema['types']['Environment']['exact_names_order'];assign=schema['types']['EnvProjection']['assignments']['exact_selected_linux_name_order'];oldnames=old['raw_schema']['types']['Environment']['exact_names_order'];i=oldnames.index('LAKE_NO_CACHE')+1
assert names==oldnames[:i]+added+oldnames[i:] and len(names)==len(set(names))==40 and len(assign)==len(set(assign))==24 and set(assign)<=set(names)
assert set(assign)-set(oldnames)==set(added);expected=copy.deepcopy(old['raw_schema']);expected['common_fields']['schema']='literal:selected_tool_observation_raw_v2';expected['types']['Environment']['exact_names_order']=names;assert expected==schema
for project in counts:
 base=C/'evidence/native-tool-observer-interface-v1/sources'/project;env=read(base/'lake/Lake/Config/Env.lean').decode();section=env.split('public def baseVars',1)[1].split('/--\nThe default search path',1)[0];assert re.findall(r'\("([A-Z_]+)",',section)+['LD_LIBRARY_PATH']==assign
 native=read(base/'lake/Lake/Util/NativeLib.lean').decode();assert 'else if Platform.isOSX then\n    "DYLD_LIBRARY_PATH"\n  else\n    "LD_LIBRARY_PATH"' in native
 constraint=d['selected_cache_forwarding_constraints']
 for name in added:
  expr=constraint['source_expressions'][name];assert expr['compute_field']+' := '+expr['compute_expression'] in env;assert '("'+name+'", '+expr['baseVars_expression']+'),' in section
 add_cache=env.split('  addCacheDirs userHome? toolchain env := do',1)[1].split('  computePkgUrlMap := do',1)[0];assert all(constraint['source_expressions'][n]['compute_field'] not in add_cache for n in added)
 assert "if url.back == '/' then url.dropEnd 1 |>.copy else url" in env
 io=read(base/'Init/System/IO.lean').decode();assert 'A `none`, causes the entry to be removed from the environment,' in io and '`some` sets the variable to the new value' in io and 'Variables are processed from left to right.' in io
 cli=read(base/'lake/Lake/CLI/Main.lean').decode();branch=cli.split('protected def env : CliM PUnit := do',1)[1].split('protected def exe',1)[0];assert 'else\n      pure config.lakeEnv.vars' in branch and 'IO.Process.spawn {cmd, args := (← takeArgs).toArray, env}' in branch
 pkg=read(base/'lake/Lake/Load/Package.lean').decode();assert 'if cfgFile.extension.isSome then\n    cfgFile.pathExists' in pkg
# Only fictional map projections: this is not actual parser/environment/runtime code.
base={n:None for n in names};distinguished=[];closed=[]
for n in assign:
 changed=dict(base);changed[n]='SYNTHETIC';assert [(k,base[k])for k in names]!=[(k,changed[k])for k in names];distinguished.append(n)
for n in added:
 v=constraint['expected_values'][n];assert all(v[k] is None for k in ['expected_A_environment_value','expected_A_Env_vars_assignment_value','expected_B_environment_value']);assert v['missing_is_not_absent'] and v['pair_key_required_even_when_null'] and v['any_observed_string_rejected']
 for value in ['',' ','null','SYNTHETIC']:
  changed=dict(base);changed[n]=value;assert [(k,base[k])for k in oldnames]==[(k,changed[k])for k in oldnames];assert [(k,base[k])for k in names]!=[(k,changed[k])for k in names];assert value is not None;closed.append({'name':n,'fictional_value':value,'old_projection_equal':True,'new_projection_distinct':True})
invalid=[names[:i]+names[i+1:],names+[names[i]],list(reversed(names)),names+['SYNTHETIC_EXTRA']];assert all(x!=names for x in invalid)
assert d['critical_gates'][0]==old['critical_gates'][0];assert d['loader_boundary']==old['loader_boundary'];assert d['ack_protocol']==old['ack_protocol'];assert d['argv_templates']==old['argv_templates'];assert d['actual_bindings']==old['actual_bindings'] and all(v is None for v in d['actual_bindings'].values());assert d['resource_proposal']==old['resource_proposal']
for flag in ['binary_reads_or_probes','compiler_isa_correspondence','execution_authorized','fixture_acceptance','full_port_complete','implementation_started','native_or_proof_commands_run','prefix_wide_scan','project_or_default_output_operations','resource_approved','runtime_acceptance']:assert d[flag] is False
assert constraint['actual_constructed_outer_map'] is None and constraint['actual_observations'] is None
assert manifest['D_both_successful_defaults_met'] is False and manifest['explicit_target_investigation_waives_D'] is False
before=copy.deepcopy(checked)
for p,w in before.items():pin(p,w)
assert checked==before
result={'schema':'native_tool_observer_v2_independent_design_metadata_audit_v1','repository_files_rehashed':len(checked),'all83_V1_root_inputs_preserved':len(root['checked_files'])==83,'source_snapshots':counts,'source_definition_anchors':118,'raw_schema_changes_only_four_names_and_version':True,'common_names':40,'assigned_names':24,'complete_coverage':True,'all24_synthetic_changes_distinguished':len(distinguished)==24,'all16_old_ambiguities_closed':closed,'four_invalid_name_vectors_distinct':True,'source_None_transport_checked_both_releases':True,'loader_ACK_argv_resource_and_actual_binding_contracts_unchanged':True,'D_met':False,'explicit_target_investigation_waives_D':False,'runtime_values_observed':False,'observer_implemented':False,'proof_tools_or_lock':False,'execution_authorized':False,'proof_acceptance':False,'full_port_complete':False}
for name,value in [('checked-inputs.json',checked),('metadata-audit.json',result)]:
 with (E/name).open('x')as out:json.dump(value,out,indent=2,sort_keys=True);out.write('\n')
print(json.dumps({'repository_files':len(checked),'source_snapshots':54,'source_anchors':118,'observed_names':40,'assigned_names':24,'synthetic_distinctions':24,'old_ambiguities_closed':16}))
