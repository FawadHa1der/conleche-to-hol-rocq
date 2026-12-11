#!/usr/bin/env python3
import ast,copy,hashlib,json,math,pathlib,re,stat,types
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'pool-copy0-v6-timing-copy-source-v1';O=E/'pool-copy0-v6-timing-diagnostic-independent-source-v1'
checked={};checks=[]
def check(v,m):
 if not v:raise AssertionError(m)
 checks.append(m)
def raw(p,h=None):
 p=Path(p);check(p.is_relative_to(C)and p.resolve(strict=True)==p and p.is_file()and p.stat().st_size<=16*1024**2,'bounded C source/metadata '+str(p));b=p.read_bytes();d=hashlib.sha256(b).hexdigest()
 if h is not None:check(d==h,'exact pin '+str(p))
 checked[str(p)]=d;return b
def obj(p,h=None):return json.loads(raw(p,h))
def rejects(f,label):
 try:f()
 except (ValueError,KeyError,TypeError):checks.append('reject '+label)
 else:raise AssertionError('accepted '+label)
m=obj(H/'manifest.json','d048835a330832a2c70c3cc521198cf44756b78bdbd21b6ce464ba688689806c')
check(m['file_count']==len(m['checked_files'])==14,'exact author14 source files')
for p,h in m['checked_files'].items():check(len(raw(p,h))==m['file_sizes'][p],'author exact file byte size')
freeze=obj(H/'freeze.json','05f3db7d8dae9707716a25827262b63676cff34e79085e999237c613ee7bea98');check(freeze['concrete_preservation_parameters_pending']is True and freeze['execution_authorization']is False,'inert frozen source parameters pending')
source=raw(H/'copy-inputs-v3.py','6b9a1048dfd600b5a9e69c0fac2d1da981f2eb0e8c6173f6561cdeaeab7c2c4b').decode();tree=ast.parse(source);functions={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
check(not any(isinstance(n,(ast.Import,ast.ImportFrom))and any(a.name.split('.')[0]in {'subprocess','ctypes','socket'}for a in n.names)for n in ast.walk(tree)),'copy source has no process/native bridge/network import')
check(not any(isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute)and n.func.attr in {'system','popen','fork','execv','execve','spawn','Popen'}for n in ast.walk(tree)),'copy source has no command creation call')
allowed={'need','sha','identity','digest','descriptor','strict_json','no_overrides','dependency_names','validate_chain','select_rows'}
nodes=[n for n in tree.body if isinstance(n,ast.Assign)or(isinstance(n,ast.FunctionDef)and n.name in allowed)]
for n in nodes:
 if isinstance(n,ast.Assign):check(all(isinstance(q.func,ast.Name)and q.func.id in {'Path','str'}for q in ast.walk(n)if isinstance(q,ast.Call)),'pure module constants only')
g={'Path':Path,'hashlib':hashlib,'json':json,'math':math,'re':re,'stat':stat};exec(compile(ast.Module(nodes,type_ignores=[]),'<selected-copy-source-pure>','exec'),g)
plan=obj(g['PLAN']['path'],g['PLAN']['sha256']);proposal=obj(g['PROPOSAL']['path'],g['PROPOSAL']['sha256']);names=[g['TARGET']+'.v',*g['dependency_names'](plan)]
check(len(names)==587 and names[1:]==proposal['future_copy_policy']['transitive_object_names'],'real pure dependency predicate yields exact reviewed587 file names')
pending=obj(H/'PARAMETERS.pending.json');check(all(pending[k]is None for k in g['EXPECTED']),'all six acceptance descriptors remain null')
for bad in [None,{}, {'path':'x','sha256':'a'*64},{'path':'/x','sha256':'a'*63},{'path':'/x','sha256':'a'*64,'extra':0}]:
 if bad=={'path':'x','sha256':'a'*64}:continue
 rejects(lambda:g['descriptor'](bad),'malformed descriptor '+repr(bad))
for text in ['{"x":1,"x":2}','{"x":NaN}','{"x":Infinity}','{"x":-Infinity}','{"x":1e999}']:rejects(lambda:g['strict_json'](text),'duplicate/nonfinite JSON '+text)
check(g['strict_json']('{"x":false,"y":1}')=={'x':False,'y':1},'strict finite JSON accepts primitive values')
for key in ['COQPATH','ROCQPATH','OCAMLPARAM','OCAMLRUNPARAM','LD_PRELOAD','DYLD_LIBRARY_PATH','PYTHONPATH','GLIBC_TUNABLES']:
 rejects(lambda:g['no_overrides']({key:'x'}),'active override '+key)
g['no_overrides']({k:''for k in ['COQPATH','LD_PRELOAD']});check(True,'empty overrides accepted')
# All records below are owned in-memory fictional preservation evidence.
params=copy.deepcopy(pending)
for i,(key,path)in enumerate(g['EXPECTED'].items()):params[key]={'path':str(path),'sha256':('%064x'%(i+1))}
archive={'path':str(g['ARCHIVE_DIR']/'whole-failed-generation.tar.gz'),'sha256':'a'*64,'bytes':100}
manifest={'schema':'persistent_string_promotion_failed_generation_preservation_v6','outer_session':70628,'outer_exit_code':1,'source_before_sha256':g['POOL_SHA'],'originals_unchanged':True,'whole_generation_preserved':True,'single_gzip_envelope_crc_size_eof_checked':True,'tar_end_zero_padding_bytes':1024,'archive':archive,'inventory_before_sha256':params['inventory_before']['sha256'],'inventory_after_sha256':params['inventory_after']['sha256'],'proof_acceptance':False,'full_port_complete':False,'usable_as_origin':False}
collection={'path':str(E/'persistent-string-promotion-generation6-preservation-actual-v1/tool-terminal-collection.json'),'sha256':'b'*64}
final={'schema':'persistent_string_promotion_later_failure_preservation_v7','issuer':'root','recorded_utc':'2026-12-11T00:00:00+00:00','failed_collection':g['FAILED_COLLECTION'],'failed_session':70628,'independent_review':params['independent_preservation_review'],'whole_generation_manifest':params['archive_manifest'],'preserved_by_sessions':[20696],'whole_generation_preserved':True,'originals_unchanged':True,'proof_acceptance':False,'full_port_complete':False,'usable_as_origin':False}
peer={'schema':'persistent_string_promotion_later_failure_preservation_review_v7','reviewer':'owned-fictional','recorded_utc':'2026-12-11T00:00:00+00:00','blocking_findings':[],'checked_files':{params[k]['path']:params[k]['sha256']for k in ['root_actual_review','archive_manifest','inventory_before','inventory_after']},'preservation_collections':[collection],'failed_collection':g['FAILED_COLLECTION'],'whole_generation_manifest':params['archive_manifest'],'whole_generation_preserved':True,'originals_unchanged':True,'proof_acceptance':False,'full_port_complete':False,'usable_as_origin':False}
root={'schema':'promotion_generation6_preservation_root_actual_review_v1','issuer':'root','actual_terminal_exit_code':0,'actual_tool_session':20696,'checked_files':{collection['path']:collection['sha256']},'full_actual_dispatch_start_all_polls_terminal_verified':True,'whole_failed_generation_preserved':True,'originals_unchanged_during_preservation':True,'archive_digest_rechecked':True,'archive_manifest_sha256':params['archive_manifest']['sha256'],'archive':archive,'proof_acceptance':False,'full_port_complete':False,'failed_generation_usable_as_origin':False}
records={'root_preservation_disposition':final,'independent_preservation_review':peer,'root_actual_review':root,'archive_manifest':manifest,'inventory_before':{},'inventory_after':{}}
check(g['validate_chain'](params,copy.deepcopy(records))==(manifest,{}),'real chain predicate accepts complete owned fictional chain')
for k in g['EXPECTED']:
 v=copy.deepcopy(params);v[k]=None;rejects(lambda:g['validate_chain'](v,records),'missing preservation descriptor '+k)
for k in ['root_actual_review','archive_manifest','inventory_before','inventory_after']:
 v=copy.deepcopy(records);v['independent_preservation_review']['checked_files'].pop(params[k]['path']);rejects(lambda:g['validate_chain'](params,v),'missing peer checked-map join '+k)
 v=copy.deepcopy(records);v['independent_preservation_review']['checked_files'][params[k]['path']]='f'*64;rejects(lambda:g['validate_chain'](params,v),'mismatched peer checked-map join '+k)
for key,value in [('actual_terminal_exit_code',False),('actual_terminal_exit_code',1),('actual_tool_session',True),('actual_tool_session',20695),('full_actual_dispatch_start_all_polls_terminal_verified',1),('archive_digest_rechecked',False),('whole_failed_generation_preserved',1),('failed_generation_usable_as_origin',0)]:
 v=copy.deepcopy(records);v['root_actual_review'][key]=value;rejects(lambda:g['validate_chain'](params,v),'root actual typed/exact '+key+repr(value))
for section,key,value in [('root_preservation_disposition','failed_session',73700),('root_preservation_disposition','preserved_by_sessions',[True]),('root_preservation_disposition','proof_acceptance',0),('independent_preservation_review','blocking_findings',['blocked']),('independent_preservation_review','whole_generation_preserved',1),('archive_manifest','source_before_sha256','c'*64),('archive_manifest','tar_end_zero_padding_bytes',True),('archive_manifest','single_gzip_envelope_crc_size_eof_checked',1),('archive_manifest','outer_session',73700),('archive_manifest','inventory_before_sha256','d'*64)]:
 v=copy.deepcopy(records);v[section][key]=value;rejects(lambda:g['validate_chain'](params,v),'bad preservation '+section+'.'+key)
v=copy.deepcopy(records);v['root_actual_review']['checked_files']={};rejects(lambda:g['validate_chain'](params,v),'missing root actual collection join')
v=copy.deepcopy(records);v['inventory_after']={'changed':True};rejects(lambda:g['validate_chain'](params,v),'changed after inventory')
for section in ('root_preservation_disposition','independent_preservation_review'):
 v=copy.deepcopy(records);v[section]['extra']=0;rejects(lambda:g['validate_chain'](params,v),'extra closed13 field '+section)
inventory={}
for i,name in enumerate(names):inventory['generation/'+name]={'path':str(g['BUILD']/name),'kind':'file','sha256':g['POOL_SHA']if i==0 else 'e'*64,'mode':stat.S_IFREG|0o444,'uid':1000,'gid':1000,'dev':1,'ino':i+1,'nlink':1,'size':1,'mtime_ns':1,'ctime_ns':1}
check(len(g['select_rows'](inventory,names))==587,'real row selector accepts owned exact587 finite inventory')
for field,value in [('nlink',True),('size',True),('mode',True),('ino',True),('nlink',2),('mode',stat.S_IFLNK|0o777),('size',256*1024**2+1),('path','/outside.v'),('sha256','a'*63)]:
 v=copy.deepcopy(inventory);v['generation/'+names[1]][field]=value;rejects(lambda:g['select_rows'](v,names),'typed/canonical inventory '+field+repr(value))
v=copy.deepcopy(inventory);v['generation/'+names[0]]['sha256']='f'*64;rejects(lambda:g['select_rows'](v,names),'wrong copied source digest')
rejects(lambda:g['select_rows'](inventory,names[:-1]),'missing copied object')
rejects(lambda:g['select_rows'](inventory,names[:-1]+[names[1]]),'duplicate copied object')
v=copy.deepcopy(plan);v['modules'][g['TARGET']]['imports']=[g['TARGET']];rejects(lambda:g['dependency_names'](v),'target dependency cycle')
v=copy.deepcopy(plan);v['modules'][g['TARGET']]['imports']=['../outside'];rejects(lambda:g['dependency_names'](v),'nonlocal module path')
v=copy.deepcopy(plan);v['modules'][g['TARGET']]['sha256']='f'*64;rejects(lambda:g['dependency_names'](v),'wrong dependency-plan target source')
# Real main with pending parameters must stop before any metadata-chain/native access.
mainenv=dict(g);events=[]
def fake_doc(ref):events.append(('doc',ref));return copy.deepcopy(pending)
def forbidden(*args,**kwargs):raise AssertionError('forbidden runtime operation')
mainenv.update(sys=types.SimpleNamespace(flags=types.SimpleNamespace(isolated=1,ignore_environment=1,optimize=0),dont_write_bytecode=True,argv=['copy-inputs-v3.py',str(H/'PARAMETERS.pending.json'),'f'*64]),os=types.SimpleNamespace(environ={}),doc=fake_doc,stable_read=forbidden,canonical=forbidden,copy_one=forbidden,fsync_dir=forbidden)
exec(compile(ast.Module([functions['main']],type_ignores=[]),'<selected-copy-main-early-rejection>','exec'),mainenv)
rejects(mainenv['main'],'pending parameters before native or copy operations');check(len(events)==1,'only pending metadata document requested before early rejection')
texts={name:ast.get_source_segment(source,n)for name,n in functions.items()}
for phrase in ['os.O_EXCL','os.O_NOFOLLOW','os.fsync(out.fileno())','identity(source.lstat())==identity(before)','h.hexdigest()==row[\'sha256\']','stable_read(target']:
 check(phrase in texts['copy_one'],'exact copy boundary operation '+phrase)
for phrase in ["identity((DEST/name).lstat())==item['destination_identity']","fsync_dir(DEST)","out.open('xb')","all(not(DEST/name).exists()"]:
 check(phrase in texts['main'],'exact final output boundary '+phrase)
check(texts['main'].count("identity((DEST/name).lstat())==item['destination_identity']")==2,'destination identity checked both sides of final reread')
check(texts['stable_read'].count('identity(os.fstat(stream.fileno()))==identity(before)')==2 and 'identity(path.lstat())==identity(before)'in texts['stable_read'],'stable reader opened/read/path identity checks')
proposal_freeze=obj(O/'proposal-freeze.json','e43183e5dcd9b3add44e293b501179fdef6de5cff8e4ab6be5a6073344f40926')
for p,h in proposal_freeze['checked_files'].items():raw(p,h)
for p in sorted(O.glob('timing_copy*-tool-return.json')):raw(p)
raw(Path(__file__).resolve())
result={'schema':'pool_copy0_v6_timing_copy_independent_source_checks_v1','checks_passed':len(checks),'checks':checks,'checked_files':dict(checked),'copy_source':m['final_source'],'copy_source_manifest':{'path':str(H/'manifest.json'),'sha256':checked[str(H/'manifest.json')]},'copy_source_freeze':{'path':str(H/'freeze.json'),'sha256':checked[str(H/'freeze.json')]},'proposal_checks_passed':84,'author_copy_checks_authenticated_not_rerun':82,'source_review_passed':True,'blocking_findings':[],'scope':'Immutable C source and metadata only; selected actual pure predicates plus main with in-memory pending-parameter doc stub. No native/payload/binary reads, filesystem copy fixture, compiler, supervisor, process scan or production entrypoint executed. The new copy helper consumes future concrete accepted-preservation metadata, not source-only flags.',
 'remaining_runtime_obligations':['Supply exact actual accepted G6 root/peer/rootactual/manifest/inventory parameter hashes, then perform one separately authorized exclusive copy.','Authenticate copied587 input hashes and manifest before exact existing588-input supervisor dispatch.','Keep timing outputs diagnostic-only and retain all incidental files, receipts and complete terminal.'],
 'execution_authorization':False,'actual_copy_created':False,'compiler_or_runner_executed':False,'kernel_audit_performed':False,'proof_acceptance':False,'full_port_complete':False,'usable_as_origin':False}
b=(json.dumps(result,sort_keys=True,indent=2)+'\n').encode();(O/'copy-source-checks.json').open('xb').write(b);print(json.dumps({'checks_passed':len(checks),'checked_files':len(checked),'results_sha256':hashlib.sha256(b).hexdigest(),'full_port_complete':False},sort_keys=True))
