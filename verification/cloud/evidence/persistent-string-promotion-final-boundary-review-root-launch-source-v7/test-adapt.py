"""Pure source fixtures. No target issuer/confirmer imports or execution."""
import ast,copy,hashlib,json,sys
from pathlib import Path
H=Path(__file__).parent
raw=(H/'adapt.py').read_bytes();assert hashlib.sha256(raw).hexdigest()=='35d893b777421c03ac86171ec14a2c84cd0a4b63ed8ce2aebaba57e886cc2134'
tree=ast.parse(raw);safe=ast.Module(body=[n for n in tree.body if not isinstance(n,ast.If)],type_ignores=[])
ns={'__file__':str(H/'adapt.py'),'__name__':'inert_source_fixture'};exec(compile(ast.fix_missing_locations(safe),str(H/'adapt.py'),'exec'),ns)
pending=json.loads((H/'PARAMETERS.pending.json').read_bytes());fake=copy.deepcopy(pending);fake['descriptors']['boundary_source_root_review']['sha256']='a'*64
cases=[]
def good(name,call):
 call();cases.append({'name':name,'result':'accepted'})
def bad(name,call):
 try:call()
 except (ValueError,AssertionError,TypeError,KeyError):cases.append({'name':name,'result':'rejected'});return
 raise AssertionError('unexpected acceptance: '+name)
def mutated(label,edit):
 p=copy.deepcopy(fake);edit(p);bad(label,lambda:ns['validate_parameters'](p))
good('one fictional full driver-root digest makes all parameter slots concrete',lambda:ns['validate_parameters'](fake))
bad('actual pending driver-root digest refuses',lambda:ns['validate_parameters'](pending))
for key in ns['REFERENCES']:
 mutated('missing descriptor '+key,lambda p,k=key:p['descriptors'].pop(k))
 mutated('wrong fixed path '+key,lambda p,k=key:p['descriptors'][k].__setitem__('path',str(H/'wrong.json')))
for key in ns['KNOWN']:mutated('wrong known digest '+key,lambda p,k=key:p['descriptors'][k].__setitem__('sha256','b'*64))
for key in ns['FALSE']:mutated('authority flag '+key,lambda p,k=key:p.__setitem__(k,True))
mutated('wrong schema',lambda p:p.__setitem__('schema','wrong'))
mutated('extra top-level field',lambda p:p.__setitem__('extra',None))
mutated('extra role',lambda p:p['descriptors'].__setitem__('extra',{}))
mutated('wrong absence root launch path',lambda p:p.__setitem__('absence_root_launch_directory',str(H)))
for digest in (None,'','f'*63,'G'*64,True,1):mutated('malformed driver-root digest '+repr(digest),lambda p,d=digest:p['descriptors']['boundary_source_root_review'].__setitem__('sha256',d))
mutated('descriptor extra field',lambda p:p['descriptors']['boundary_source_root_review'].__setitem__('extra',False))
old={name:(ns['OLD']/name).read_bytes()for name in ns['BASELINES']};reports={};transformed={}
for name,raw in old.items():
 assert hashlib.sha256(raw).hexdigest()==ns['BASELINES'][name]
 new,report=ns['transform'](name,raw,fake);reports[name]=report;transformed[name]=new
 good('exact target parses but is never executed '+name,lambda new=new:ast.parse(new))
 assert report['string_literal_count']==(32 if name=='issue-capsule.py'else 7)
 good('exact string count '+name,lambda:None)
 assert report['count_literal_changes']==(1 if name=='issue-capsule.py'else 0)
 good('exact integer count '+name,lambda:None)
 before=ast.parse(raw);after=ast.parse(new)
 assert ns['definitions'](before,raw)==ns['definitions'](after,new)
 good('all function bytes preserved '+name,lambda:None)
 assert report['all_other_AST_unchanged']is True
 good('remaining AST conserved '+name,lambda:None)
 bad('changed baseline hash rejected '+name,lambda name=name,raw=raw:ns['transform'](name,raw+b'\n',fake))
 bad('pending parameters refuse target transformation '+name,lambda name=name,raw=raw:ns['transform'](name,raw,pending))
 values=ns['replacements'](name,fake);constants=[n.value for n in ast.walk(after)if isinstance(n,ast.Constant)and type(n.value)is str]
 assert all(v not in constants for v in values)
 good('all old mutable strings removed '+name,lambda:None)
 assert report['root_issuance_or_confirmation_executed']is False
 good('transformation scope remains inert '+name,lambda:None)
issuer=transformed['issue-capsule.py'].decode();confirm=transformed['confirm-boundary.py'].decode()
assert 'len(pins)+2<=16384 and total<2*2**30'in issuer
good('two reserved slots and unchanged total byte bound',lambda:None)
for fragment in ('len(children)<=32','s.st_size<=256*2**20','p.stat().st_size<=64*2**20','os.fsync(f.fileno())',"with p.open('xb')"):
 assert fragment in issuer;good('preserved issuer predicate '+fragment,lambda:None)
assert "p.add_argument(\"--collection-sha256\",required=True)"in confirm and "p.add_argument(\"--outcome-sha256\",required=True)"in confirm and "p.add_argument(\"--capsule-sha256\",required=True)"in confirm
good('three mandatory confirmer CLI hashes retained',lambda:None)
assert "'command-request.json'"in issuer and "'tool':'exec_command'"in issuer and 'exec_command('not in issuer
good('issuer prepares request metadata without invoking tool',lambda:None)
# Invoke only our authored adapter main with a fake source reader returning pending
# parameters. The exact refusal must precede any baseline or artifact operation.
read_calls=[];saved_reader=ns['read_source'];saved_argv=sys.argv
try:
 ns['read_source']=lambda p,h:(read_calls.append((str(p),h))or ns['encode'](pending))
 sys.argv=[str(H/'adapt.py'),'--parameters-path',str(H/'PARAMETERS.pending.json'),'--parameters-sha256',hashlib.sha256(ns['encode'](pending)).hexdigest()]
 bad('main refuses pending before target reads or output writes',lambda:ns['main']())
 assert len(read_calls)==1 and read_calls[0][0]==str(H/'PARAMETERS.pending.json')
 good('only pending parameter read requested on refusal',lambda:None)
finally:ns['read_source']=saved_reader;sys.argv=saved_argv
for name in ('issue-capsule.candidate.py','confirm-boundary.candidate.py','source-generation.json'):
 assert not(H/name).exists();good('no actual candidate emitted '+name,lambda:None)
result={'schema':'persistent_string_promotion_boundary_root_launch_v7_pure_fixture_results_v1','source':{'path':str(H/'adapt.py'),'sha256':hashlib.sha256((H/'adapt.py').read_bytes()).hexdigest()},'test_source':{'path':str(Path(__file__)),'sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()},'total':len(cases),'positive':sum(c['result']=='accepted'for c in cases),'refusal':sum(c['result']=='rejected'for c in cases),'cases':cases,'fictional_driver_root_digest_used_only_in_memory':True,'target_module_imported_or_executed':False,'actual_candidate_sources_written':False,'actual_capsule_or_request_created':False,'actual_runtime_operations':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False,'preserved_functions':{name:report['unchanged_functions']for name,report in reports.items()}}
b=(json.dumps(result,indent=2,sort_keys=True)+'\n').encode();out=H/'pure-fixture-results.json'
with out.open('xb')as f:f.write(b)
print(json.dumps({'report':{'path':str(out),'sha256':hashlib.sha256(b).hexdigest()},'total':result['total'],'positive':result['positive'],'refusal':result['refusal'],'target_runtime_executed':False},sort_keys=True))
