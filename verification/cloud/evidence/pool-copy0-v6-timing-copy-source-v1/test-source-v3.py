#!/usr/bin/env python3
"""Source/metadata and pure fictional acceptance fixtures; never invokes main/copy."""
import ast,copy,hashlib,json,os,pathlib,re,stat,sys
H=pathlib.Path(__file__).parent.resolve();source=H/'copy-inputs-v3.py';raw=source.read_bytes();tree=ast.parse(raw)
allowed=[n for n in tree.body if isinstance(n,(ast.Import,ast.ImportFrom,ast.Assign,ast.FunctionDef)) and not(isinstance(n,ast.FunctionDef) and n.name=='main')]
ns={'__name__':'pure_fixture','__file__':str(source)};exec(compile(ast.Module(body=allowed,type_ignores=[]),str(source),'exec'),ns)
checks=[]
def ok(v,name):
 if not v:raise AssertionError(name)
 checks.append(name)
def reject(fn,name):
 try:fn()
 except (ValueError,KeyError,TypeError):checks.append(name);return
 raise AssertionError('accepted invalid fixture: '+name)
planpath=pathlib.Path(ns['PLAN']['path']);planraw=planpath.read_bytes();ok(hashlib.sha256(planraw).hexdigest()==ns['PLAN']['sha256'],'pinned plan bytes');plan=json.loads(planraw)
proposalpath=pathlib.Path(ns['PROPOSAL']['path']);proposalraw=proposalpath.read_bytes();ok(hashlib.sha256(proposalraw).hexdigest()==ns['PROPOSAL']['sha256'],'pinned proposal bytes');proposal=json.loads(proposalraw)
objects=ns['dependency_names'](plan);ok(len(objects)==586 and objects==proposal['future_copy_policy']['transitive_object_names'],'exact independently recomputed586 object order');ok('AguaLArenaPoolCopy0.vo' not in objects,'target object excluded')
for key,value in [('module_count',693),('order',plan['order'][:-1])]:
 x=copy.deepcopy(plan);x[key]=value;reject(lambda x=x:ns['dependency_names'](x),'reject changed plan '+key)
x=copy.deepcopy(plan);x['modules']['AguaLArenaPoolCopy0']['sha256']='0'*64;reject(lambda:ns['dependency_names'](x),'reject changed source')
x=copy.deepcopy(plan);x['modules']['AguaLArenaPoolCopy0Loop']['imports']=['AguaLArenaPoolCopy0Loop'];reject(lambda:ns['dependency_names'](x),'reject dependency cycle')
x=copy.deepcopy(plan);x['modules']['AguaLArenaPoolCopy0']['imports']=['../escape'];reject(lambda:ns['dependency_names'](x),'reject lexical module escape')
refs={k:{'path':str(p),'sha256':str(i)*64} for i,(k,p) in enumerate(ns['EXPECTED'].items(),1)}
p={'schema':'pool_copy0_v6_timing_copy_parameters_v1',**refs,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
false={'proof_acceptance':False,'full_port_complete':False,'usable_as_origin':False};pres={'whole_generation_preserved':True,'originals_unchanged':True,**false}
collection=ns['FAILED_COLLECTION'];archive={'path':str(ns['ARCHIVE_DIR']/'whole-failed-generation.tar.gz'),'sha256':'b'*64,'bytes':1234}
final={'schema':'persistent_string_promotion_later_failure_preservation_v7','issuer':'root','failed_session':70628,'independent_review':refs['independent_preservation_review'],'whole_generation_manifest':refs['archive_manifest'],'preserved_by_sessions':[1234],'failed_collection':collection,'recorded_utc':'fictional',**pres}
preservation_collection={'path':str(ns['E']/'persistent-string-promotion-generation6-preservation-actual-v1/tool-terminal-collection.json'),'sha256':'c'*64}
peer={'schema':'persistent_string_promotion_later_failure_preservation_review_v7','blocking_findings':[],'whole_generation_manifest':refs['archive_manifest'],'failed_collection':collection,'checked_files':{refs[k]['path']:refs[k]['sha256'] for k in ('root_actual_review','archive_manifest','inventory_before','inventory_after')},'preservation_collections':[preservation_collection],'recorded_utc':'fictional','reviewer':'fictional-peer',**pres}
root={'schema':'promotion_generation6_preservation_root_actual_review_v1','issuer':'root','actual_terminal_exit_code':0,'actual_tool_session':1234,'whole_failed_generation_preserved':True,'originals_unchanged_during_preservation':True,'archive_digest_rechecked':True,'archive_manifest_sha256':refs['archive_manifest']['sha256'],'archive':archive,'proof_acceptance':False,'full_port_complete':False,'failed_generation_usable_as_origin':False,'full_actual_dispatch_start_all_polls_terminal_verified':True,'checked_files':{preservation_collection['path']:preservation_collection['sha256']}}
manifest={'schema':'persistent_string_promotion_failed_generation_preservation_v6','outer_session':70628,'outer_exit_code':1,'source_before_sha256':ns['POOL_SHA'],'single_gzip_envelope_crc_size_eof_checked':True,'tar_end_zero_padding_bytes':1024,'archive':archive,'inventory_before_sha256':refs['inventory_before']['sha256'],'inventory_after_sha256':refs['inventory_after']['sha256'],**pres}
records={'root_preservation_disposition':final,'independent_preservation_review':peer,'root_actual_review':root,'archive_manifest':manifest,'inventory_before':{'fictional':'value'},'inventory_after':{'fictional':'value'}}
ok(ns['validate_chain'](p,records)==(manifest,records['inventory_before']),'fictional accepted preservation chain')
for key in ns['EXPECTED']:
 x=copy.deepcopy(p);x[key]=None;reject(lambda x=x:ns['validate_chain'](x,records),'reject unresolved '+key)
 x=copy.deepcopy(p);x[key]['path']='/tmp/alternate.json';reject(lambda x=x:ns['validate_chain'](x,records),'reject relocated '+key)
for record,key,value in [('root_preservation_disposition','issuer','peer'),('root_preservation_disposition','failed_session',73700),('root_preservation_disposition','preserved_by_sessions',[]),('independent_preservation_review','blocking_findings',['blocked']),('root_actual_review','actual_terminal_exit_code',1),('root_actual_review','actual_terminal_exit_code',False),('root_actual_review','actual_tool_session',True),('root_actual_review','full_actual_dispatch_start_all_polls_terminal_verified',False),('root_actual_review','checked_files',{}),('independent_preservation_review','checked_files',{}),('independent_preservation_review','preservation_collections',[]),('root_actual_review','actual_tool_session',999),('root_actual_review','archive_digest_rechecked',False),('root_actual_review','archive_manifest_sha256','0'*64),('archive_manifest','source_before_sha256','0'*64),('archive_manifest','single_gzip_envelope_crc_size_eof_checked',False),('archive_manifest','tar_end_zero_padding_bytes',0),('archive_manifest','inventory_before_sha256','0'*64),('archive_manifest','originals_unchanged',False),('inventory_after','fictional','changed')]:
 x=copy.deepcopy(records);x[record][key]=value;reject(lambda x=x:ns['validate_chain'](p,x),'reject '+record+'.'+key)
for record in ('root_preservation_disposition','independent_preservation_review','archive_manifest'):
 for flag in ('proof_acceptance','full_port_complete','usable_as_origin'):
  x=copy.deepcopy(records);x[record][flag]=True;reject(lambda x=x:ns['validate_chain'](p,x),'reject inappropriate acceptance '+record+'.'+flag)
for bad in ['{"a":1,"a":2}','{"a":NaN}','{"a":Infinity}','{"a":-Infinity}','{"a":1e999}','{"a":-1e999}']:
 reject(lambda bad=bad:ns['strict_json'](bad),'reject noncanonical JSON '+bad)
ok(ns['strict_json']('{"a":1}')=={'a':1},'ordinary strict JSON accepted')
ns['no_overrides']({});ok(True,'empty overrides accepted')
for key in ['COQPATH','ROCQPATH','OCAMLPARAM','OCAMLRUNPARAM','LD_PRELOAD','DYLD_LIBRARY_PATH','PYTHONPATH','GLIBC_TUNABLES']:
 reject(lambda key=key:ns['no_overrides']({key:'fictional'}),'reject active override '+key)
names=['AguaLArenaPoolCopy0.v',*objects];inventory={}
for i,name in enumerate(names):
 inventory['generation/'+name]={'path':str(ns['BUILD']/name),'kind':'file','nlink':1,'mode':stat.S_IFREG|0o600,'uid':0,'gid':0,'dev':1,'ino':i+1,'mtime_ns':1,'ctime_ns':1,'sha256':ns['POOL_SHA'] if i==0 else 'e'*64,'size':17}
ok(len(ns['select_rows'](inventory,names))==587,'fictional587 accepted inventory rows')
for key,value in [('kind','directory'),('nlink',2),('nlink',True),('mode',stat.S_IFLNK|0o777),('size',True),('size',-1),('sha256','wrong'),('path','/tmp/alternate.vo')]:
 x=copy.deepcopy(inventory);x['generation/'+names[1]][key]=value;reject(lambda x=x:ns['select_rows'](x,names),'reject invalid row '+key+str(value))
reject(lambda:ns['select_rows'](inventory,names[:-1]),'reject omission')
reject(lambda:ns['select_rows'](inventory,names[:-1]+[names[0]]),'reject duplicate')
main=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='main');calls=[ast.unparse(n.func) for n in ast.walk(main) if isinstance(n,ast.Call)];ok(not any(n in calls for n in ('subprocess.run','os.system','exec','eval')),'main has no command launch')
source_text=raw.decode();ok("identity((DEST/name).lstat())==item['destination_identity']" in source_text and source_text.count("identity((DEST/name).lstat())==item['destination_identity']")==2,'final destination identity before and after reread')
for node in ast.walk(tree):
 if isinstance(node,ast.Import):ok(all(x.name not in ('subprocess','tarfile','shutil') for x in node.names),'no process/extract framework import')
ok('main' not in ns and ns['CHECKED']=={},'main/copy/read helpers never invoked')
result={'schema':'pool_copy0_v6_timing_copy_source_checks_v1','source':{'path':str(source),'sha256':hashlib.sha256(raw).hexdigest()},'checks_passed':True,'checks':checks,'check_count':len(checks),'checked_files':{str(source):hashlib.sha256(raw).hexdigest(),str(planpath):hashlib.sha256(planraw).hexdigest(),str(proposalpath):hashlib.sha256(proposalraw).hexdigest()},'source_only':True,'fictional_data_only_for_acceptance_fixtures':True,'actual_copy_created':False,'native_payloads_read':False,'compiler_or_runner_executed':False,'proof_acceptance':False,'full_port_complete':False}
b=(json.dumps(result,sort_keys=True,indent=2)+'\n').encode()
with (H/'source-checks-v3.json').open('xb') as f:f.write(b)
print(json.dumps({'checks_passed':True,'check_count':len(checks),'result_sha256':hashlib.sha256(b).hexdigest(),'actual_copy_created':False,'compiler_or_runner_executed':False},sort_keys=True))
