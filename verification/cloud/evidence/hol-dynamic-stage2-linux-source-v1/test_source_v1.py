"""Finite pure fixtures; repository source/frozen metadata reads only."""
import ast
import copy
import hashlib
import json
from pathlib import Path

R = Path('/workspace/conleche-to-hol-rocq')
C = R/'verification/cloud'
D = C/'evidence/hol-dynamic-stage2-linux-source-v1'
S = C/'evidence/hol-dynamic-stage2-linux-source-design-v1'
source = (C/'hol_stage2_linux_source_v1.py').read_text()
tree = ast.parse(source)
assert all(isinstance(n,(ast.Import,ast.ImportFrom,ast.FunctionDef,ast.Assign,ast.Expr)) for n in tree.body)
assert all(n.module == 'pathlib' for n in tree.body if isinstance(n,ast.ImportFrom))
assert all(a.name in ('hashlib','json','math','re','shlex') for n in tree.body if isinstance(n,ast.Import) for a in n.names)
scope = {}
exec(compile(tree, '<pure-source-contract>', 'exec'), scope)
inventory_bytes = (S/'inventory.json').read_bytes()
audit_bytes = (S/'exact-audit-contract.json').read_bytes()
inventory = json.loads(inventory_bytes)
inputs = {r['source']:(R/r['source']).read_bytes() for r in inventory['loads']}
templates = {n:(D/'controls-v2'/(n.lower()+'.ml.in')).read_bytes() for n in (*scope['CONTROLS'],scope['BOOTSTRAP'])}
results = []
def good(name, predicate):
    assert predicate, name
    results.append({'case':name,'passed':True})
def bad(name, callback):
    try:
        callback()
    except (ValueError,TypeError,KeyError):
        results.append({'case':name,'rejected':True})
    else:
        raise AssertionError(name)

plan = scope['source_plan'](inventory_bytes,audit_bytes,inputs,templates)
good('frozen35loads33preserved36compiles', len(plan['load_rows'])==35 and sum(r['preserved_source'] is not None for r in plan['load_rows'])==33 and plan['new_compiles']==36)
good('allactualanchorsnullandreadinessfalse', all(x is None for x in plan['anchors'].values()) and plan['source_candidate_ready'] is False and plan['full_port_complete'] is False)
good('unchangedauditimplicitopensandparser', plan['load_rows'][1]['opens']==['Hol_fast','Con_leche'] and not plan['load_rows'][1]['preprocess'] and plan['load_rows'][-2]['opens']==['Hol_fast','Con_leche'] and plan['load_rows'][-2]['preprocess'])
changed=dict(inputs);changed[next(iter(changed))]+=b'\n'
bad('changedhistoricalsource',lambda:scope['source_plan'](inventory_bytes,audit_bytes,changed,templates))
bad('changedexactquotations',lambda:scope['source_plan'](inventory_bytes,audit_bytes+b'\n',inputs,templates))
bad('duplicatejsonkey',lambda:scope['strict_json'](b'{"x":1,"x":2}'))
bad('nonfinitejson',lambda:scope['strict_json'](b'{"x":NaN}'))
bad('overflowfloatjson',lambda:scope['strict_json'](b'{"x":1e999}'))
good('finitedecimaljson',scope['strict_json'](b'{"sampling_seconds":0.1}')=={'sampling_seconds':0.1})
objects=['/fictional/build/'+r['unit'].lower()+'.cmo' for r in plan['load_rows']]
config={'run_directory':'/fictional/trial','nonce':'a'*64,'request_sha256':'b'*64,'object_paths':objects}
rendered=scope['render_controls'](plan,templates,config)
good('threeconcreteinmemorytemplates',len(rendered)==3 and all(b'@@CONFIG@@' not in b for b in rendered.values()))
for name, edit in [
    ('shortnonce',lambda d:d.update(nonce='abc')),
    ('duplicateobject',lambda d:d['object_paths'].__setitem__(1,d['object_paths'][0])),
    ('wrongloadorder',lambda d:d['object_paths'].reverse()),
    ('extrapath',lambda d:d['object_paths'].append('/fictional/extra.cmo')),
    ('pathtraversal',lambda d:d.update(run_directory='/fictional/../trial')),
    ('controlcharacter',lambda d:d.update(run_directory='/fictional/trial\n')),
    ('unknownconfigkey',lambda d:d.update(parent_pid=446))]:
    mutation=copy.deepcopy(config);edit(mutation)
    bad(name,lambda mutation=mutation:scope['render_controls'](plan,templates,mutation))
bad('noplanfieldcanenableruntime',lambda:scope['require_runtime_ready']({'execution_authorized':True,'source_candidate_ready':True}))
for name,b in templates.items():
    good('nohistoricalpathorhardcodedparent_'+name,b'/Users/' not in b and b'62504' not in b and b'58e9e30' not in b)
    good('noinitializingserverglobal_'+name,b'Native_dynamic_restore_stage2_server.' not in b and b'Native_dynamic_restore_stage2_linux_baseline.' not in b)
good('terminalhasnoloadqueue',b'Dynlink.loadfile' not in templates[scope['CONTROLS'][1]] and b'"shutdown.txt"' in templates[scope['CONTROLS'][1]])
good('onlybaselineexecutesthefixedloadlist',sum(b'Dynlink.loadfile' in b for b in templates.values())==1)
env={'PATH':'/fictional/prefix/bin:/usr/bin:/bin','OCAMLLIB':'/fictional/prefix/lib/ocaml','OCAMLPATH':'/fictional/prefix/lib','CAML_LD_LIBRARY_PATH':'/fictional/prefix/lib/stublibs','HOLLIGHT_DIR':'/fictional/core','HOME':'/fictional/old-home','TMPDIR':'/fictional/old-tmp','LANG':'C','LC_ALL':'C','TZ':'UTC'}
old=[{'label':'fixture'+str(i)}for i in range(105)]+[{'label':'link','command':['ocamlc','unix.cma','zarith.cma','/fictional/core/a.cmo','/fictional/base/b.cmo','-o','remaining100.byte']}]
recipe=scope['recipe'](plan,old,env,'/fictional/build','/fictional/prefix','/fictional/core','/fictional/prefix/lib/ocaml',{'zarith':'/fictional/prefix/lib/zarith','camlp5':'/fictional/prefix/lib/camlp5'},['/fictional/core','/fictional/base'],'/fictional/prefix/lib/ocaml/dynlink/dynlink.cma')
good('exact36compiles1link',len(recipe['compile_and_link'])==37 and all(r['label'].startswith('compile_')for r in recipe['compile_and_link'][:-1]) and recipe['compile_and_link'][-1]['label']=='link')
link=recipe['compile_and_link'][-1]['command'];start=link.index('zarith.cma')
good('explicitdynlinkandunchangedpriorobjectorder',link[start+1:start+4]==['/fictional/prefix/lib/ocaml/dynlink/dynlink.cma','/fictional/core/a.cmo','/fictional/base/b.cmo'])
good('metadataandsupervisorcommandsunfilled',recipe['metadata_commands'] is None and recipe['runtime_supervisor_command'] is None and recipe['execution_authorized'] is False)
good('sameexactdynamicloadorder',recipe['dynamic_load_object_order']==objects)
units=['Dynlink',scope['BOOTSTRAP']]+[r['unit']for r in plan['load_rows']]
providers=[{'unit':n,'cmi_sha256':'1'*64,'cmi_crc':'a'*32,'object_sha256':'2'*64,'object_crc':'a'*32,'imports':{},'globals':[],'primitives':[],'shared_libraries':[],'origin':'toolchain' if n=='Dynlink' else 'fresh36'}for n in units]
closure=scope['provider_closure'](providers,units[:2],units[2:])
good('R0plus35withoutnumericguess',closure['terminal_registry']==units and closure['actual_authentication'] is False)
for name, edit in [
    ('ambiguousprovider',lambda d:d.append(copy.deepcopy(d[0]))),
    ('selfcrcmismatch',lambda d:d[0].update(object_crc='b'*32)),
    ('unknownimport',lambda d:d[0]['imports'].update(Missing='a'*32)),
    ('wrongimportcrc',lambda d:d[1]['imports'].update(Dynlink='b'*32)),
    ('forwardinitializer',lambda d:d[0]['globals'].append(units[-1])),
    ('unknownorigin',lambda d:d[0].update(origin='old-Mac-CMI'))]:
    mutation=copy.deepcopy(providers);edit(mutation)
    bad(name,lambda mutation=mutation:scope['provider_closure'](mutation,units[:2],units[2:]))
output={'schema':'hol_stage2_linux_pure_source_tests_v1','cases':results,'case_count':len(results),'all_passed':True,
        'actual_compiler_or_kernel_execution':False,'actual_provider_authentication':False,'execution_authorized':False,'proof_acceptance':False,'full_port_complete':False}
with (D/'pure-source-tests-v1.json').open('x')as f:json.dump(output,f,indent=2,sort_keys=True);f.write('\n')
with (D/'source-plan-v1.json').open('x')as f:json.dump(plan,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'case_count':len(results),'all_passed':True,'runtime_ready':False}))
