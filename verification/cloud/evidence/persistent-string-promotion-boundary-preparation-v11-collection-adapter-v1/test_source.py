"""Fictional pure helpers only; actual recollection/reader never invoked."""
import ast,copy,hashlib,json
from pathlib import Path
O=Path(__file__).parent;source=O/'recollect.draft01.py';raw=source.read_bytes();assert hashlib.sha256(raw).hexdigest()=='689a59a9e6bd0939ad24c0c7e1980f0fa22cb433022d7e6bc148963626348547'
ns={'__name__':'_source_only_fictional','__file__':str(source)};exec(compile(raw,str(source),'exec'),ns);checks=[]
def check(label,value):
 if not value:raise AssertionError(label)
 checks.append(label)
def bad(label,call):
 try:call()
 except (ValueError,TypeError,KeyError):checks.append(label);return
 raise AssertionError(label)
for name in ['construct','main','read_fixed','preserved_documents']:
 def forbidden(*a,_name=name,**kw):raise AssertionError('forbidden '+_name)
 ns[name]=forbidden
original={'tool':'fictional','arguments':{'session_id':7},'tool_result':{'output':'fictional','chunk_id':'fictional'},'recorded_utc':'2000-01-01 00:00:00 UTC'};before=copy.deepcopy(original);stamp='2001-01-01T00:00:00+00:00';new=ns['replace_recorded_utc'](original,stamp)
check('input unchanged',original==before);check('only recording field changes',new=={**before,'recorded_utc':stamp});new['arguments']['session_id']=8;check('deep copy preserves original',original==before)
check('strict ordinary JSON',ns['strict'](b'{"x":1}')=={'x':1})
for raw in [b'{"x":1,"x":2}',b'{"x":NaN}',b'{"x":Infinity}',b'{"x":-Infinity}',b'{"x":1e999}']:bad('strict reject '+repr(raw),lambda raw=raw:ns['strict'](raw))
check('whole-second clock parsing preserves second',ns['clock_text']('2000-01-01 00:00:00 UTC').isoformat()=='2000-01-01T00:00:00+00:00')
for text in ['2000-1-1 00:00:00 UTC','2000-01-01T00:00:00+00:00','2000-01-01 00:00:00.9 UTC','2000-01-01 00:00:00 PST',None]:bad('clock form reject '+repr(text),lambda text=text:ns['clock_text'](text))
for text in ['2000-01-01T00:00:00','2000-01-01T00:00:00+01:00',None]:bad('UTC reject '+repr(text),lambda text=text:ns['utc'](text))
tree=ast.parse(raw if False else source.read_bytes());funcs={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
construct=ast.get_source_segment(source.read_text(),funcs['construct']);check('three serial observations from two call sites',construct.count('datetime.datetime.now(datetime.timezone.utc).isoformat()')==2 and "for role in ['poll1','poll2']"in construct)
check('explicit full original restoration',"need(restored==old,'all original actual values conserved')"in construct)
check('no inferred time',not any(isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute)and n.func.attr in ['replace','timedelta']for n in ast.walk(funcs['construct'])))
check('originals disjoint from output directory',all(not Path(ref['path']).is_relative_to(ns['DEST'])for ref in ns['FIXED'].values()))
for role,ref in ns['FIXED'].items():
 b=Path(ref['path']).read_bytes();check('exact observed original metadata '+role,len(b)==ref['bytes']and hashlib.sha256(b).hexdigest()==ref['sha256'])
result={'schema':'promotion_v13_retained_return_recollection_author_source_tests_v1','source':{'path':str(source),'sha256':hashlib.sha256(source.read_bytes()).hexdigest()},'checks_passed':True,'check_count':len(checks),'checks':checks,'actual_construct_or_reader_or_validator_called':False,'fixture_helpers_only':True,'no_original_mutations':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(O/'test-results.json').open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'check_count':len(checks),'source_sha256':result['source']['sha256'],'actual_construct_or_reader_or_validator_called':False,'full_port_complete':False},sort_keys=True))
