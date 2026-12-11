"""Independent held-control source review; no generated control is executed."""
import ast,copy,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
A=E/'persistent-string-promotion-v13-control-adapter-source-v1';O=Path(__file__).parent
checked={};checks=[]
def need(label,value):
 if not value:raise AssertionError(label)
 checks.append(label)
def read(path,sha=None):
 p=Path(path);need('bounded source domain '+p.name,p.is_relative_to(C)and not p.is_symlink())
 raw=p.read_bytes();need('bounded source metadata '+p.name,len(raw)<=16*2**20)
 h=hashlib.sha256(raw).hexdigest();need('exact source pin '+p.name,sha is None or h==sha)
 need('no source pin conflict '+p.name,str(p)not in checked or checked[str(p)]==h);checked[str(p)]=h;return raw
def doc(path,sha=None):return json.loads(read(path,sha))
manifest=doc(A/'manifest-v2.json','4be6de15ec044292cc947be2bbdd991316fe211713d20f990c681f45954b6715')
freeze=doc(A/'freeze-v2.json','5d8360ef60bcc89a1b2d527c8f66d40dccd7b115e4383d03f2c2b0f6731ed87b')
need('author30 finite metadata pins',len(manifest['files'])==30)
for p,h in manifest['files'].items():
 b=read(p,h);need('manifest byte census '+Path(p).name,len(b)==manifest['sizes'][p])
need('manifest freeze join',freeze['manifest']=={'path':str(A/'manifest-v2.json'),'sha256':checked[str(A/'manifest-v2.json')]})
raw=read(A/'build.draft02.py','ff6c53226d00b23c3c18f869cbead411806bdf81ba8b0980227d07e01b577f87')
old_source=read(A/'build.py','179724b44cd6ea9249abba2b67e935b6f33c566e9730e07c7207cdc566a27316')
need('only strict issuer fallback removal from frozen original',old_source.count(b"review.get('issuer','root')=='root'")==1 and raw==old_source.replace(b"review.get('issuer','root')=='root'",b"review.get('issuer')=='root'"))
tree=ast.parse(raw)
need('only inert builder top level',all(isinstance(n,(ast.Import,ast.ImportFrom,ast.Assign,ast.FunctionDef))or isinstance(n,ast.Expr)and isinstance(n.value,ast.Constant)and isinstance(n.value.value,str)for n in tree.body))
allowed_imports={'ast','copy','hashlib','json','math','re','pathlib'}
need('closed builder imports',all((n.module if isinstance(n,ast.ImportFrom)else n.names[0].name)in allowed_imports for n in tree.body if isinstance(n,(ast.Import,ast.ImportFrom))))
calls=[n for n in ast.walk(tree)if isinstance(n,ast.Call)]
need('no filesystem/runtime capability calls',all(not(isinstance(n.func,ast.Attribute)and n.func.attr in {'read_bytes','read_text','open','stat','lstat','create_owner','make_provider','summary','accounting','system','run','Popen'})and not(isinstance(n.func,ast.Name)and n.func.id in {'open','exec','eval','compile'})for n in calls))
ns={'__name__':'_independent_held_control_builder'}
exec(compile(raw,str(A/'build.draft02.py'),'exec',dont_inherit=True,optimize=0),ns)
def enc(value):return (json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def hashof(raw):return hashlib.sha256(raw).hexdigest()
def refusal(label,call):
 try:call()
 except (ValueError,TypeError,KeyError,AssertionError):checks.append(label);return
 raise AssertionError('accepted forbidden case: '+label)
proposal=json.loads(read(ns['PROPOSAL']['path'],ns['PROPOSAL']['sha256']))
base_sources={k:read(*v)for k,v in ns['BASELINES'].items()}
base_commands={k:read(v['path'],v['sha256'])for k,v in ns['COMMAND_BASELINES'].items()}
base_request=read(ns['WRITER_REQUEST_BASELINE']['path'],ns['WRITER_REQUEST_BASELINE']['sha256'])
def make_fixture(role):
 paths={'root_launch':str(O/'EXPLICITLY_FICTIONAL_IN_MEMORY_ONLY'/role)}
 if role=='post_request':paths['root_post_review']=str(O/'EXPLICITLY_FICTIONAL_IN_MEMORY_ONLY/post-root-review.json')
 actual=proposal['paths']['capture'if role=='capture_issue'else'writer']
 source_path=actual['SELF']if role!='post_request'else paths['root_launch']+'/review-writer.py'
 review_path=actual['RUNNER_REVIEW']if role=='capture_issue'else actual['ROOT_REVIEW']if role=='writer_issue'else paths['root_post_review']
 refs={};meta={ns['PROPOSAL']['path']:read(ns['PROPOSAL']['path'],ns['PROPOSAL']['sha256'])}
 for key,ref in ns['COMMAND_BASELINES'].items():meta[ref['path']]=base_commands[key]
 meta[ns['WRITER_REQUEST_BASELINE']['path']]=base_request
 def put(name,path,bytes_):
  refs[name]={'path':path,'sha256':hashof(bytes_)};meta[path]=bytes_;return refs[name]
 source=put('source',source_path,b'# Fictional in-memory successor, never written or executed.\n')
 command=json.loads(base_commands[role]);command['argv'][5:8]=[source_path,source['sha256'],source['sha256']]
 if role!='post_request':command['root_request_path']=actual['REQUEST']
 suffix='/post-command-template.json'if role=='post_request'else'/command-template.json'
 put('command_template',str(Path(source_path).parent)+suffix,enc(command))
 if role=='capture_issue':
  request={'schema':'persistent_string_promotion_boundary_preparation_root_disposition_v1','issuer':'root','issued_utc':None,'source':source,'runner_root_source_review':{'path':review_path,'sha256':None},'binding':{'path':actual['BINDING'],'sha256':'f'*64},'materializer':{'path':str(E/'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py'),'sha256':'5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71'},'materializer_root_source_review':{'path':str(C/'persistent-string-promotion-boundary-builder-root-source-review-v8.json'),'sha256':'aba1a9306377b4ca93ca66ad98700e3af75688d872bf1d4377a90688fd625188'},'proof_acceptance':False,'full_port_complete':False}
  put('root_request_template',str(Path(source_path).parent)+'/root-request-template.json',enc(request))
 elif role=='writer_issue':
  request=json.loads(base_request);request['source']=source
  put('root_request_template',str(Path(source_path).parent)+'/root-request-template.json',enc(request))
  put('preparation_acceptance',actual['PREPARATION_ACCEPTANCE'],enc({'schema':'persistent_string_promotion_boundary_preparation_root_actual_acceptance_v2','issuer':'root','actual_full_preparation_accepted':True,'proof_acceptance':False,'full_port_complete':False,'fixture':'not an actual acceptance'}))
 review={'issuer':'root','source_review_passed':True,'blocking_findings':[],'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False,'checked_files':{v['path']:v['sha256']for k,v in refs.items()if k!='preparation_acceptance'},'command_template':refs['command_template'],'fixture':'not an actual source clearance'}
 put('root_source_review',review_path,enc(review))
 return {'schema':'promotion_v13_held_control_parameters_v1','role':role,'paths':paths,'descriptors':refs,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False},meta
def replace_doc(params,metadata,key,fn,join=True):
 params,metadata=copy.deepcopy(params),dict(metadata);ref=params['descriptors'][key];value=json.loads(metadata[ref['path']]);fn(value);raw=enc(value);ref['sha256']=hashof(raw);metadata[ref['path']]=raw
 if join and key!='root_source_review':
  rr=params['descriptors']['root_source_review'];review=json.loads(metadata[rr['path']])
  if ref['path']in review['checked_files']:review['checked_files'][ref['path']]=ref['sha256']
  if key=='command_template':review['command_template']=copy.deepcopy(ref)
  b=enc(review);rr['sha256']=hashof(b);metadata[rr['path']]=b
 return params,metadata
def masked_ast(source):
 tree=ast.parse(source)
 class Mask(ast.NodeTransformer):
  def visit_Constant(self,node):
   if type(node.value)is str:node.value='<string>'
   return node
 return ast.dump(Mask().visit(tree),include_attributes=False)
def own_literal_map(role,p,refs):
 actual=proposal['paths']['capture'if role=='capture_issue'else'writer']
 rel=lambda path,base:str(Path(path).relative_to(base))
 if role=='capture_issue':
  return {
   'persistent-string-promotion-boundary-preparation-source-v8':rel(str(Path(actual['SELF']).parent),E),
   'persistent-string-promotion-boundary-preparation-root-launch-v9':rel(p['root_launch'],E),
   'persistent-string-promotion-boundary-preparation-root-source-review-v8.json':rel(actual['RUNNER_REVIEW'],C),
   'persistent-string-promotion-boundary-preparation-root-disposition-v9.json':rel(actual['REQUEST'],C),
   'persistent-string-promotion-boundary-preparation-v9':rel(actual['ATTEMPT'],E),
   'persistent-string-promotion-boundary-bindings-v7':rel(actual['DEST'],E)}
 if role=='writer_issue':
  return {
   'persistent-string-promotion-gate-materialization-source-v5':rel(str(Path(actual['SELF']).parent),E),
   'persistent-string-promotion-gate-materialization-root-launch-v8':rel(p['root_launch'],E),
   'persistent-string-promotion-gate-materialization-root-source-review-v5.json':rel(actual['ROOT_REVIEW'],C),
   'persistent-string-promotion-final-boundary-review-root-capsule-v8.json':rel(actual['CAPSULE'],C),
   'persistent-string-promotion-final-boundary-review-v8/independent-final-boundary-review.json':rel(actual['REPORT'],E),
   'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v7.json':rel(actual['PREPARATION_ACCEPTANCE'],C),
   'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v8.json':rel(actual['BOUNDARY_ACCEPTANCE'],C),
   'persistent-string-promotion-gate-materialization-v8':rel(actual['ATTEMPT'],E),
   'persistent-string-promotion-boundary-bindings-v7/root-one-shot-gate.json':rel(actual['DEST']+'/root-one-shot-gate.json',E),
   'persistent-string-promotion-gate-materialization-root-request-v8.json':rel(actual['REQUEST'],C),
   '11e87f5465cb16ad6617019a26434d5f0c74674bce20b9418bd8f76b4fdede45':refs['root_request_template']['sha256'],
   'a47def7a08b10eb47190ac637f60916e5ebc1d3d1deda1d2136346eee5ce29ec':refs['command_template']['sha256'],
   '767ba2be785339b5fe38163152edc40ce41408a9a19a539a97f8ac9a5ab9566e':refs['root_source_review']['sha256'],
   'a2634904ebae164578a9bda4dcc2e1233d8fae5b1c33dc98ade8ba56fdcc5db1':refs['preparation_acceptance']['sha256']}
 return {
  'persistent-string-promotion-gate-materialization-root-launch-v8':rel(p['root_launch'],E),
  'persistent-string-promotion-gate-materialization-root-post-root-source-review-v8.json':rel(p['root_post_review'],C),
  str(E/'persistent-string-promotion-gate-materialization-root-launch-v8/review-writer.py'):refs['source']['path'],
  str(E/'persistent-string-promotion-gate-materialization-root-launch-v8/post-command-template.json'):refs['command_template']['path'],
  '33b6796d7771e5747cf3486bcc0d6de2deeac353d5d5525d1027e03c2b506cde':refs['source']['sha256'],
  '6193ac29c3abfe9eb8fd57f1e614d993a2d8ce0d171bddc77b7bcde46d0f9178':refs['command_template']['sha256'],
  'persistent-string-promotion-gate-materialization-root-request-v8.json':rel(actual['REQUEST'],C)}
role_reports={}
for role in base_sources:
 params,meta=make_fixture(role);old=base_sources[role];new,conservation=ns['build_control'](role,old,params,meta)
 need(role+' candidate remains in-memory bytes',type(new)is bytes)
 need(role+' complete non-string AST unchanged',masked_ast(old)==masked_ast(new))
 oldconstants=[n.value for n in ast.walk(ast.parse(old))if isinstance(n,ast.Constant)and type(n.value)is str]
 newconstants=[n.value for n in ast.walk(ast.parse(new))if isinstance(n,ast.Constant)and type(n.value)is str]
 mapping=own_literal_map(role,params['paths'],params['descriptors'])
 need(role+' independently enumerated entire literal transformation',[mapping.get(v,v)for v in oldconstants]==newconstants)
 need(role+' exact substitution occurrence count',sum(v in mapping for v in oldconstants)=={'capture_issue':6,'writer_issue':15,'post_request':8}[role])
 for old_node,new_node in zip(ast.parse(old).body,ast.parse(new).body):
  if isinstance(old_node,(ast.FunctionDef,ast.ClassDef)):
   need(role+' helper bytes '+old_node.name,ast.get_source_segment(old.decode(),old_node)==ast.get_source_segment(new.decode(),new_node))
 for flag in ('execution_authorization','proof_acceptance','full_port_complete','operational_source_placement_performed','actual_control_invoked','actual_acceptance_created'):
  need(role+' false '+flag,conservation[flag]is False)
 call=lambda p,m:ns['build_control'](role,old,p,m)
 refusal(role+' wrong frozen baseline',lambda:ns['build_control'](role,old+b'\n',params,meta))
 for key in ('execution_authorization','proof_acceptance','full_port_complete'):
  bad=copy.deepcopy(params);bad[key]=0
  refusal(role+' nonboolean false '+key,lambda:call(bad,meta))
 bad=copy.deepcopy(params);bad['descriptors']['source']['sha256']='0'*64
 refusal(role+' source descriptor hash tamper',lambda:call(bad,meta))
 badmeta=dict(meta);badmeta.pop(params['descriptors']['source']['path'])
 refusal(role+' missing source metadata',lambda:call(params,badmeta))
 badmeta=dict(meta);badmeta[params['descriptors']['source']['path']]=bytearray(b'not immutable')
 refusal(role+' mutable metadata refused',lambda:call(params,badmeta))
 badmeta=dict(meta);badmeta['extra']=b'x'*(16*2**20+1)
 refusal(role+' metadata leaf bound',lambda:call(params,badmeta))
 del badmeta
 badmeta=dict(meta);large=b'x'*(16*2**20)
 for i in range(9):badmeta['fictional-bounded-extra-'+str(i)]=large
 refusal(role+' total metadata bound even for aliased bytes',lambda:call(params,badmeta))
 del badmeta,large
 for badpath in [str(E)+'/x/../y',str(E)+'/x//y',str(E)+'/.env',str(C)+'/outside_evidence',str(E)+'/x\\y',str(E)+'/x\x00y']:
  bad=copy.deepcopy(params);bad['paths']['root_launch']=badpath
  refusal(role+' noncanonical/unsafe launch path '+repr(badpath),lambda:call(bad,meta))
 for name,change in [
  ('cwd',lambda d:d.__setitem__('cwd','/tmp')),
  ('bootstrap',lambda d:d['argv'].__setitem__(4,'pass')),
  ('interpreter',lambda d:d['argv'].__setitem__(0,'/bin/python3')),
  ('argv length',lambda d:d['argv'].append(None)),
  ('filled late argument',lambda d:d['argv'].__setitem__(-1,'a'*64)),
  ('integer authorization',lambda d:d.__setitem__('execution_authorization',0)),
  ('extra field',lambda d:d.__setitem__('extra',None))]:
  p,m=replace_doc(params,meta,'command_template',change)
  refusal(role+' authenticated semantic command mutation '+name,lambda:call(p,m))
 for name,change in [
  ('source check omission',lambda d:d['checked_files'].pop(params['descriptors']['source']['path'])),
  ('source check wrong SHA',lambda d:d['checked_files'].__setitem__(params['descriptors']['source']['path'],'0'*64)),
  ('blocker',lambda d:d.__setitem__('blocking_findings',['blocker'])),
  ('passed integer',lambda d:d.__setitem__('source_review_passed',1)),
  ('issuer mismatch',lambda d:d.__setitem__('issuer','not-root')),
  ('issuer omitted',lambda d:d.pop('issuer'))]:
  p,m=replace_doc(params,meta,'root_source_review',change)
  refusal(role+' authenticated review mutation '+name,lambda:call(p,m))
 if role!='post_request':
  for name,change in [('issued',lambda d:d.__setitem__('issued_utc','2026-12-11T00:00:00+00:00')),('schema',lambda d:d.__setitem__('schema','wrong')),('proof integer',lambda d:d.__setitem__('proof_acceptance',0))]:
   p,m=replace_doc(params,meta,'root_request_template',change)
   refusal(role+' authenticated request mutation '+name,lambda:call(p,m))
 if role=='capture_issue':
  p,m=replace_doc(params,meta,'root_request_template',lambda d:d['materializer'].__setitem__('sha256','0'*64))
  refusal(role+' wrong final MAT hash',lambda:call(p,m))
 if role=='writer_issue':
  for name,change in [('accepted false',lambda d:d.__setitem__('actual_full_preparation_accepted',False)),('accepted integer',lambda d:d.__setitem__('actual_full_preparation_accepted',1)),('wrong schema',lambda d:d.__setitem__('schema','wrong')),('proof true',lambda d:d.__setitem__('proof_acceptance',True))]:
   p,m=replace_doc(params,meta,'preparation_acceptance',change)
   refusal(role+' authenticated preparation mutation '+name,lambda:call(p,m))
 role_reports[role]={'literal_occurrences':{'capture_issue':6,'writer_issue':15,'post_request':8}[role],'all_remaining_AST_and_helpers_unchanged':True,'fixture_generated_source_sha256':hashof(new),'candidate_written':False,'candidate_executed':False}
for raw_json in (b'{"a":1,"a":2}',b'{"a":NaN}',b'{"a":Infinity}',b'{"a":-Infinity}',b'{"a":1e999}',b'{"a":-1e999}'):
 refusal('independent strict JSON '+raw_json.decode(),lambda:ns['strict'](raw_json))
need('typed deep equality rejects nested bool/int',not ns['same']({'a':[False]},{'a':[0]}))
read(Path(__file__))
record={'schema':'promotion_v13_held_control_independent_source_review_v1','reviewer':'/root/control_adapters/request_controls_peer','source_author':'/root/control_adapters','source_review_passed':True,'blocking_findings':[],'check_count':len(checks),'checks':checks,'checked_files':dict(sorted(checked.items())),'source':{'path':str(A/'build.draft02.py'),'sha256':checked[str(A/'build.draft02.py')]},'author_manifest':{'path':str(A/'manifest-v2.json'),'sha256':checked[str(A/'manifest-v2.json')]},'author_freeze':{'path':str(A/'freeze-v2.json'),'sha256':checked[str(A/'freeze-v2.json')]},'role_results':role_reports,'scope':'Exact three held source transforms, independently constructed fictional in-memory metadata only. No actual controls, source placement, payload/provider replay or proof.','root_issuer_scope':'The selected draft02 requires an explicit issuer field equal to root. Independent tests rehash and remove that field for every role and require refusal. Exact record descriptors and concrete source clearance remain caller obligations.','later_closure_and_concrete_source_review_required':True,'all_final_parameters_resolved':False,'actual_control_invoked':False,'actual_acceptance_created':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(O/'final-review.json').open('x')as f:json.dump(record,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'source_review_passed':True,'check_count':len(checks),'checked_files':len(checked),'review_sha256':hashof((O/'final-review.json').read_bytes()),'actual_control_invoked':False,'full_port_complete':False},sort_keys=True))
