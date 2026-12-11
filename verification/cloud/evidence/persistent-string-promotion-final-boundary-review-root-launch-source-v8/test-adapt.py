"""Pure in-memory V8 source fixtures; never execute target modules."""
import ast,copy,hashlib,json,sys
from pathlib import Path
H=Path(__file__).parent
raw=(H/'adapt.py').read_bytes();assert hashlib.sha256(raw).hexdigest()=='7c70eb6ff53e066d4881dcd8f2684ec146f29ebeb72e6faa39375c18f4b6d9ba'
tree=ast.parse(raw);safe=ast.Module(body=[n for n in tree.body if not isinstance(n,ast.If)],type_ignores=[]);ns={'__file__':str(H/'adapt.py'),'__name__':'pure_source_fixture'};exec(compile(ast.fix_missing_locations(safe),str(H/'adapt.py'),'exec'),ns)
pending=json.loads((H/'PARAMETERS.pending.json').read_bytes());unknown=sorted(k for k,v in pending['descriptors'].items()if v['sha256']is None)
assert unknown==['boundary_source_root_review','capsule_template','command_template','terminal_contract','writer_source_root_review']
fake=copy.deepcopy(pending)
for key,char in zip(unknown,'abcde'):fake['descriptors'][key]['sha256']=char*64
cases=[]
def good(label,fn):fn();cases.append({'name':label,'result':'accepted'})
def bad(label,fn):
 try:fn()
 except(ValueError,AssertionError,KeyError,TypeError):cases.append({'name':label,'result':'rejected'});return
 raise AssertionError('unexpected acceptance '+label)
def mutated(label,edit):
 p=copy.deepcopy(fake);edit(p);bad(label,lambda:ns['validate_parameters'](p))
good('five fictional concrete future digests accepted in memory only',lambda:ns['validate_parameters'](fake))
bad('actual five-null pending configuration refused',lambda:ns['validate_parameters'](pending))
for key in ns['PATHS']:
 mutated('missing role '+key,lambda p,k=key:p['descriptors'].pop(k))
 mutated('wrong fixed path '+key,lambda p,k=key:p['descriptors'][k].__setitem__('path',str(H/'wrong.json')))
for key in unknown:mutated('single unresolved future role '+key,lambda p,k=key:p['descriptors'][k].__setitem__('sha256',None))
for key in ns['KNOWN']:mutated('changed accepted control '+key,lambda p,k=key:p['descriptors'][k].__setitem__('sha256','f'*64))
for key in ns['FALSE']:mutated('non-inert authority '+key,lambda p,k=key:p.__setitem__(k,True))
mutated('wrong schema',lambda p:p.__setitem__('schema','wrong'))
mutated('extra parameter field',lambda p:p.__setitem__('extra',None))
mutated('extra role',lambda p:p['descriptors'].__setitem__('extra',{}))
mutated('changed accepted absence directory',lambda p:p.__setitem__('absence_root_launch_directory',str(H)))
for digest in ('','f'*63,'G'*64,True,1):mutated('malformed future root digest '+repr(digest),lambda p,d=digest:p['descriptors']['boundary_source_root_review'].__setitem__('sha256',d))
mutated('descriptor extra key',lambda p:p['descriptors']['boundary_source_root_review'].__setitem__('extra',False))
old={name:(ns['OLD']/name).read_bytes()for name in ns['BASELINES']};reports={};transformed={}
for name,raw in old.items():
 assert hashlib.sha256(raw).hexdigest()==ns['BASELINES'][name]
 new,report=ns['transform'](name,raw,fake);reports[name]=report;transformed[name]=new
 good('candidate parses without target execution '+name,lambda new=new:ast.parse(new))
 assert report['string_literal_count']==(16 if name=='issue-capsule.py'else 7);good('exact changed string occurrence count '+name,lambda:None)
 assert report['integer_literal_changes']==0;good('no count literal changed '+name,lambda:None)
 assert ns['definitions'](ast.parse(raw),raw)==ns['definitions'](ast.parse(new),new);good('all helper bytes and AST conserved '+name,lambda:None)
 before=[(type(n.value).__name__,n.value)for n in ast.walk(ast.parse(raw))if isinstance(n,ast.Constant)and type(n.value)is not str];after=[(type(n.value).__name__,n.value)for n in ast.walk(ast.parse(new))if isinstance(n,ast.Constant)and type(n.value)is not str]
 assert before==after;good('all non-string constants conserved '+name,lambda:None)
 assert report['all_other_AST_unchanged']is True;good('all remaining AST conserved '+name,lambda:None)
 bad('wrong frozen baseline rejected '+name,lambda name=name,raw=raw:ns['transform'](name,raw+b'\n',fake))
 bad('pending parameters block source transformation '+name,lambda name=name,raw=raw:ns['transform'](name,raw,pending))
 values=ns['replacements'](name,fake);newconstants=[n.value for n in ast.walk(ast.parse(new))if isinstance(n,ast.Constant)and type(n.value)is str]
 assert all(v not in newconstants for v in values);good('all exact old mutable strings replaced '+name,lambda:None)
issuer=transformed['issue-capsule.py'].decode();confirm=transformed['confirm-boundary.py'].decode();report=reports['issue-capsule.py'];hash_changes=[v for v in report['changes']if len(v['before'])==64 and all(c in '0123456789abcdef'for c in v['before'])]
assert len(hash_changes)==4 and len(report['changes'])-len(hash_changes)==12;good('issuer12 path occurrences and4 hash occurrences',lambda:None)
for role,digest in ns['KNOWN'].items():assert repr(digest)in issuer;good('accepted fixed control preserved '+role,lambda:None)
for fragment in ('len(pins)+2<=16384 and total<2*2**30','len(children)<=32','s.st_size<=256*2**20','p.stat().st_size<=64*2**20','os.fsync(f.fileno())',"with p.open('xb')"):
 assert fragment in issuer;good('preserved predicate '+fragment,lambda:None)
# Extract and evaluate only the pure integer admission expression from target AST.
t=ast.parse(transformed['issue-capsule.py']);pred=[n.test for n in t.body if isinstance(n,ast.Assert)and ast.unparse(n.test)=='len(pins) + 2 <= 16384 and total < 2 * 2 ** 30'];assert len(pred)==1
admission=compile(ast.Expression(pred[0]),'<pure count and size predicate>','eval')
def fits(count,total):return eval(admission,{'len':len},{'pins':range(count),'total':total})
assert fits(16382,2*2**30-1);good('two future slots admit16382 leaves below2GiB',lambda:None)
assert not fits(16383,0);good('two future slots reject16383 leaves',lambda:None)
assert not fits(1,2*2**30);good('strict unchanged2GiB boundary rejects equality',lambda:None)
assert all(x in confirm for x in ('--collection-sha256','--outcome-sha256','--capsule-sha256'));good('three mandatory confirmer CLI pins retained',lambda:None)
assert "'command-request.json'"in issuer and "'tool':'exec_command'"in issuer and 'exec_command('not in issuer;good('issuer only describes actual request without tool invocation',lambda:None)
reads=[];saved=ns['read_source'];argv=sys.argv
try:
 ns['read_source']=lambda p,h:(reads.append(str(p))or ns['encode'](pending));sys.argv=[str(H/'adapt.py'),'--parameters-path',str(H/'PARAMETERS.pending.json'),'--parameters-sha256',hashlib.sha256(ns['encode'](pending)).hexdigest()]
 bad('adapter main rejects pending before baseline or output access',lambda:ns['main']());assert reads==[str(H/'PARAMETERS.pending.json')];good('only pending parameter read requested on refusal',lambda:None)
finally:ns['read_source']=saved;sys.argv=argv
for name in ('issue-capsule.candidate.py','confirm-boundary.candidate.py','source-generation.json'):
 assert not(H/name).exists();good('no runtime candidate output '+name,lambda:None)
result={'schema':'persistent_string_promotion_boundary_root_launch_v8_pure_fixture_results_v1','source':{'path':str(H/'adapt.py'),'sha256':hashlib.sha256((H/'adapt.py').read_bytes()).hexdigest()},'test_source':{'path':str(Path(__file__)),'sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()},'total':len(cases),'positive':sum(x['result']=='accepted'for x in cases),'refusal':sum(x['result']=='rejected'for x in cases),'cases':cases,'future_control_digests_fictional_only_in_memory':True,'target_module_imported_or_executed':False,'actual_runtime_candidates_written':False,'actual_capsule_or_request_created':False,'current_process_absence_observed':False,'actual_runtime_operations':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False,'preserved_functions':{name:r['unchanged_functions']for name,r in reports.items()}}
b=(json.dumps(result,indent=2,sort_keys=True)+'\n').encode();p=H/'pure-fixture-results.json'
with p.open('xb')as f:f.write(b)
print(json.dumps({'report':{'path':str(p),'sha256':hashlib.sha256(b).hexdigest()},'total':result['total'],'positive':result['positive'],'refusal':result['refusal'],'target_runtime_executed':False},sort_keys=True))
