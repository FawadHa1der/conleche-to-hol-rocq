"""Exercise the exact source-generator main handoff with metadata-only mocks; no output writes."""
import ast,copy,hashlib,json,types
from pathlib import Path
H=Path(__file__).resolve().parent;OLD=H.parent;checks=[]
def check(value,label):
    if not value:raise AssertionError(label)
    checks.append(label)
def loaded(path):
    raw=path.read_bytes();ns={'__name__':'_owned_main_handoff_fixture','__file__':str(path)}
    exec(compile(raw,str(path),'exec',dont_inherit=True,optimize=0),ns);return raw,ns
original_raw,original=loaded(OLD/'build-source.py')
fixed_raw,fixed=loaded(H/'build-source.shadow-corrected.py')
retry_raw,retry=loaded(H/'build-source.py')
delta=json.loads((H/'generator-delta.json').read_bytes())
check(hashlib.sha256(original_raw).hexdigest()==delta['original_generator']['sha256']=='bf80692f07b2c7d1eadf61351fb1cf2ec10cb6b23de3f8e7059e98f10de9ba0f','original failing generator is preserved exactly')
change=delta['shadow_change'];check(original_raw.decode().count(change['old'])==1 and original_raw.decode().replace(change['old'],change['new']).encode()==fixed_raw,'only one local loop target and its descriptor uses change')
reverse=retry_raw.decode()
for row in reversed(delta['retry_literal_changes']):
    check(reverse.count(row['new'])==row['count'],'exact inverse retry route change '+row['old'][:70]);reverse=reverse.replace(row['new'],row['old'])
check(reverse.encode()==fixed_raw,'all retry source bytes are explained by the closed route changes')
def defs(raw):return {n.name:n for n in ast.parse(raw).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
a,b=defs(original_raw),defs(fixed_raw)
check(set(a)==set(b),'same generator definition set')
check(all(ast.dump(a[k])==ast.dump(b[k])for k in a if k!='main'),'all non-main generator definitions unchanged by shadow fix')
normalized=copy.deepcopy(b['main'])
for node in ast.walk(normalized):
    if isinstance(node,ast.Name)and node.id=='descriptor_ref':node.id='value'
check(ast.dump(normalized)==ast.dump(a['main']),'main AST differs only in local descriptor variable binding/use')
class ReachedRender(Exception):pass
def exercise(ns,parameters,path,expect_good):
    parameter_path=path/'owned-fictional-main-parameters.json';calls=[];observed=[]
    baselines={str(ns['OLD']/name):(ns['OLD']/name).read_bytes()for name in ns['BASELINES']}
    parameter_bytes=(json.dumps(parameters,sort_keys=True)+'\n').encode()
    def source_read(p,d):
        p=str(p);calls.append(p)
        if p==str(parameter_path):return parameter_bytes
        return baselines.get(p,b'{}')
    class Parser:
        def add_argument(self,*a,**kw):pass
        def parse_args(self):return types.SimpleNamespace(parameters_path=str(parameter_path),parameters_sha256='1'*64)
    def render(value,baselines,metadata):
        observed.append(copy.deepcopy(value));ns['validate_parameters'](value)
        check(value==parameters,'corrected main delivers full original parameter object to render')
        raise ReachedRender()
    ns['argparse']=types.SimpleNamespace(ArgumentParser=Parser);ns['source_read']=source_read;ns['render']=render
    try:ns['main']()
    except ReachedRender:check(expect_good,'corrected main reaches render with valid full parameters')
    except ValueError as error:check(not expect_good and str(error)=='exact source parameter fields','original main reproduces exact retained shadowing refusal')
    else:raise AssertionError('unexpected output stage entered')
    check(len(observed)==1,'one bounded handoff attempted')
    check(not parameter_path.exists(),'fictional parameter file never written')
    check(len(calls)==len(set(calls)),'metadata reads do not repeat or walk referenced maps')
old_parameters=json.loads((OLD/'parameters.resolved.json').read_bytes())
exercise(original,copy.deepcopy(old_parameters),original['H'],False)
exercise(fixed,copy.deepcopy(old_parameters),fixed['H'],True)
parameters=json.loads((H/'parameters.template.json').read_bytes())
for key,path in retry['PATHS'].items():
    if parameters['descriptors'][key]is None:parameters['descriptors'][key]=retry['ref'](path,hashlib.sha256(('owned-fictional-'+key).encode()).hexdigest())
parameters['descriptors']['binding']=retry['ref'](retry['E']/'persistent-string-promotion-boundary-selection-v8-draft/owned-fictional-binding.json',hashlib.sha256(b'owned-fictional-binding').hexdigest())
exercise(retry,parameters,retry['GENERATOR_H'],True)
check(all(not(retry['H']/name).exists()for name in ('review.py','CONTRACT.json','source-generation.json')),'main fixtures never enter actual source write stage')
print(json.dumps({'schema':'persistent_string_promotion_boundary_driver_v4_retry_main_handoff_checks_v1','checks_passed':len(checks),'checks':checks,'original_failing_generator_sha256':hashlib.sha256(original_raw).hexdigest(),'shadow_corrected_generator_sha256':hashlib.sha256(fixed_raw).hexdigest(),'retry_generator_sha256':hashlib.sha256(retry_raw).hexdigest(),'fixture_scope':'Exact generator main with fake argument parser and metadata reader; exits at render handoff before every write.','runtime_operations':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
