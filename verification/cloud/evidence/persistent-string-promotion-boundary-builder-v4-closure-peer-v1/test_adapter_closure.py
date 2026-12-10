"""Independent source-only adapter/closure fixtures; no actual interpreter bytes.

The exact shared predicate first runs with dictionary-only fictional observations
using its fixed real digest labels. True-buffer adapter cases explicitly replace
the expected Python digest with SHA256(fictional bytes) in isolated namespaces.
No actual alias or binary is read. No prepare/materialize/gate is executed.
"""
import ast
import copy
import hashlib
import json
from pathlib import Path, PurePosixPath

E=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence')
PINNED={
 'outer':(E/'launch-persistent-string-promotion-actual-v9.py','c56b5ef1ceab031936659f1c95c5d086150a3127f5d7303032e373a3fcfa9a6f'),
 'helper':(E/'persistent-string-promotion-recovery-gate-source-v9/observed_input_closure.py','912b12de6cd7595fb7b3c96dadee84cb2991206c6abceb1e3b986e59732ae9d9'),
 'adapter':(E/'persistent-string-promotion-boundary-builder-source-v4/retained-snapshot-v4.py.txt','dd2a798a937f95fb30f34057fd295b1f959ee943a80911c5d63062e4b6864116'),
 'getter':(E/'persistent-string-promotion-boundary-builder-source-v4/prepared-snapshot-access.py.txt','36747011cada051e83be3667a5af6689271570432082ad43cd66d0bec9fe552f'),
 'v3':(E/'persistent-string-promotion-boundary-builder-source-v3/materialize_boundary.py','723bfaff98e69a26868b438e960b925df6a47ed51a9cb2a2d91befb5a963ab4f')}
raws={}
for name,(p,h)in PINNED.items():
    raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==h;raws[name]=raw
def sha(b):return hashlib.sha256(b).hexdigest()
def require(v,message):
    if not v:raise ValueError(message)
H={'Path':PurePosixPath,'require':require};exec(compile(raws['helper'],str(PINNED['helper'][0]),'exec'),H)
alias,canonical,actual_sha=(H[k]for k in('V9_PYTHON_ALIAS','V9_PYTHON_CANONICAL','V9_PYTHON_SHA'))
gate=str(E/'FICTIONAL_CLOSURE/gate.json');normal=str(E/'FICTIONAL_CLOSURE/normal')
checks=[]
def check(v):assert v
def yes(name,fn):fn();checks.append({'name':name,'expected':'pass','passed':True})
def no(name,fn):
    try:fn()
    except(ValueError,KeyError,TypeError,UnicodeDecodeError)as error:
        checks.append({'name':name,'expected':'refuse','passed':True,'error':str(error)});return
    raise AssertionError('unexpected acceptance: '+name)

class DictionarySnapshot:
    """Fictional accounting labels only, never a physical or byte observation."""
    def __init__(self):
        self.files={canonical:actual_sha,alias:actual_sha,normal:'a'*64};self.calls=[]
        self.targets={canonical:canonical,alias:canonical,normal:normal};self.lexical={}
    def bind(self,p):
        self.calls.append(p);return PurePosixPath(self.lexical.get(p,p)),PurePosixPath(self.targets[p])
def dictionary_fixture(change=None):
    snapshot=DictionarySnapshot();pins={canonical:actual_sha,normal:'a'*64}
    if change:change(snapshot,pins)
    observed=copy.deepcopy(snapshot.files);inputs=copy.deepcopy(pins)
    H['v9_validate_observed_input_closure'](snapshot,PurePosixPath(gate),pins)
    check(snapshot.files==observed and pins==inputs)
    return snapshot,pins
yes('exact helper accepts fictional fixed-alias accounting without map mutation',dictionary_fixture)
for name,change in[
 ('missing canonical observation',lambda s,p:s.files.pop(canonical)),
 ('missing canonical input pin',lambda s,p:p.pop(canonical)),
 ('alias appears in canonical input map',lambda s,p:p.update({alias:actual_sha})),
 ('alias observed hash differs',lambda s,p:s.files.update({alias:'b'*64})),
 ('canonical observed hash differs',lambda s,p:s.files.update({canonical:'b'*64})),
 ('canonical input hash differs',lambda s,p:p.update({canonical:'b'*64})),
 ('alias resolves to different target',lambda s,p:s.targets.update({alias:normal})),
 ('nonalias resolves elsewhere',lambda s,p:s.targets.update({normal:canonical})),
 ('lexical binding changes',lambda s,p:s.lexical.update({normal:canonical})),
 ('ordinary observed pin omitted',lambda s,p:p.pop(normal)),
 ('ordinary observed hash changed',lambda s,p:s.files.update({normal:'b'*64})),
 ('noncanonical observed path',lambda s,p:s.files.update({'relative':'b'*64})),
]:no('shared predicate refuses '+name,lambda change=change:dictionary_fixture(change))
snapshot,pins=dictionary_fixture(lambda s,p:s.files.update({gate:'c'*64}))
yes('existing exact gate-file exception remains unbound',lambda:check(gate not in snapshot.calls and gate not in pins))

def selected_nodes(raw):
    tree=ast.parse(raw);result=[]
    for n in tree.body:
        if isinstance(n,ast.FunctionDef)and n.name=='v9_validate_observed_input_closure':result.append(n)
        elif isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id in('V9_PYTHON_ALIAS','V9_PYTHON_CANONICAL','V9_PYTHON_SHA')for t in n.targets):result.append(n)
    return result
yes('shared helper exact four-node AST equals V9 outer',lambda:check(len(selected_nodes(raws['helper']))==4 and ast.dump(ast.Module(body=selected_nodes(raws['helper']),type_ignores=[]),include_attributes=False)==ast.dump(ast.Module(body=selected_nodes(raws['outer']),type_ignores=[]),include_attributes=False)))

B={'__name__':'_fictional_v4_retained_adapter'}
exec(compile(raws['v3'],str(PINNED['v3'][0]),'exec'),B)
fictional_python=b'FICTIONAL interpreter bytes for pure adapter fixtures\n'
fictional_sha=sha(fictional_python)
B['PYTHON_SHA']=fictional_sha
exec(compile(raws['adapter'],str(PINNED['adapter'][0]),'exec'),B)
exec(compile(raws['getter'],str(PINNED['getter'][0]),'exec'),B)
F={'Path':PurePosixPath,'require':require};exec(compile(raws['helper'],str(PINNED['helper'][0]),'exec'),F)
F['V9_PYTHON_SHA']=fictional_sha
def fixture():
    buffers={canonical:fictional_python,normal:b'one\rtwo\nlast\n',normal+'.json':b'{"x":1}\n',normal+'.bad':b'a\n\xff',normal+'.empty':b''}
    memory=B['Memory']({p:sha(v)for p,v in buffers.items()},buffers)
    return memory,B['RetainedSnapshot'](memory)
def closure(memory,snapshot):F['v9_validate_observed_input_closure'](snapshot,PurePosixPath(gate),dict(memory.pins))
m,s=fixture();yes('snapshot lexical map independent and initially empty',lambda:check(s.files=={}and s.files is not m.files))
s.bind(canonical);s.bind(alias)
yes('both binds authenticate without creating snapshot observations',lambda:check(s.files=={}and canonical in m.files and alias not in m.files))
s.read(alias)
yes('alias read records only requested lexical alias',lambda:check(s.files=={alias:fictional_sha}and alias not in m.pins and alias not in m.buffers and alias not in m.inputs))
no('Memory canonical read does not substitute for explicit snapshot read',lambda:closure(m,s))
s.file(canonical)
yes('explicit canonical snapshot read completes true-buffer alias closure',lambda:closure(m,s))
yes('nonretaining snapshot read returns hash',lambda:check(s.read(alias,retain=False)==fictional_sha))
yes('canonical read returns retained authentic bytes',lambda:check(s.read(canonical)==fictional_python))
for p in(canonical,alias):
    m,s=fixture();m.buffers[canonical]=b'changed fictional bytes'
    no('bind rehashes actual supplied bytes '+p,lambda p=p:s.bind(p))
for expected in('a'*64,False,1):
    m,s=fixture();no('alias expected hash rejects '+repr(expected),lambda expected=expected:s.file(alias,expected))
m,s=fixture();m.pins[canonical]='a'*64;no('alias rejects changed canonical pin',lambda:s.read(alias))
m,s=fixture();m.pins.pop(canonical);no('alias rejects missing canonical pin',lambda:s.read(alias))
m,s=fixture();no('unknown interpreter alias is not modeled',lambda:s.read(alias+'-unexpected'))
m,s=fixture();yes('json completed bytes record lexical observation',lambda:check(s.json(normal+'.json')=={'x':1}and s.files=={normal+'.json':m.pins[normal+'.json']}))
m,s=fixture();it=s.lines(normal)
yes('lines creation alone makes no observation',lambda:check(s.files=={}))
yes('first line preserves carriage return and still no completed observation',lambda:check(next(it)=='one\rtwo\n'and s.files=={}))
it.close();yes('closed partial iterator records no completion',lambda:check(s.files=={}))
m,s=fixture();yes('normal full iterator exhaustion records exact lexical pin',lambda:check(list(s.lines(normal))==['one\rtwo\n','last\n']and s.files=={normal:m.pins[normal]}))
m,s=fixture();it=s.lines(normal+'.bad');next(it)
no('UTF8 failure is not completion',lambda:next(it));yes('UTF8 failure leaves lexical map untouched',lambda:check(s.files=={}))
m,s=fixture();yes('empty iterator normal exhaustion records completion',lambda:check(list(s.lines(normal+'.empty'))==[]and s.files=={normal+'.empty':m.pins[normal+'.empty']}))
m,s=fixture();other=B['RetainedSnapshot'](m);s.file(normal)
yes('separate snapshots do not share observations',lambda:check(other.files=={}and other.files is not s.files and m.files is not s.files))

def prepared():
    m,s=fixture();s.file(canonical);s.file(alias);s.file(normal)
    m._prepared_snapshot=s;m._prepared_snapshot_identity=(s,s.files);m._prepared_snapshot_observations=dict(s.files)
    return m,s
m,s=prepared();yes('getter retrieves exact prepared object and independent saved copy',lambda:check(B['prepared_snapshot'](m)is s and m._prepared_snapshot_observations is not s.files))
for name,change in[
 ('missing snapshot',lambda m,s:delattr(m,'_prepared_snapshot')),
 ('fresh empty fallback',lambda m,s:setattr(m,'_prepared_snapshot',B['RetainedSnapshot'](m))),
 ('replacement observation dictionary',lambda m,s:setattr(s,'files',dict(s.files))),
 ('omitted ordinary lexical observation',lambda m,s:s.files.pop(normal)),
 ('omitted canonical observation',lambda m,s:s.files.pop(canonical)),
 ('omitted alias observation',lambda m,s:s.files.pop(alias)),
 ('live lexical map used as saved copy',lambda m,s:setattr(m,'_prepared_snapshot_observations',s.files)),
 ('Memory map used as saved copy',lambda m,s:setattr(m,'_prepared_snapshot_observations',m.files)),
 ('changed saved-copy value',lambda m,s:m._prepared_snapshot_observations.update({normal:'a'*64})),
 ('missing identity anchor',lambda m,s:delattr(m,'_prepared_snapshot_identity')),
 ('wrong snapshot identity anchor',lambda m,s:setattr(m,'_prepared_snapshot_identity',(object(),s.files))),
 ('wrong dictionary identity anchor',lambda m,s:setattr(m,'_prepared_snapshot_identity',(s,dict(s.files)))),
]:
    m,s=prepared();change(m,s);no('prepared getter refuses '+name,lambda m=m:B['prepared_snapshot'](m))

# Exact reconstruction of the superseded getter previously read at e2e383d4.
# This is only a preserved draft-interface counterexample, never an actual result.
old_getter=raws['getter'].decode().replace(
 "require(type(observed)is dict and observed is not snapshot.files and observed is not memory.files and\n         snapshot.files==observed,'prepared lexical observation map changed or copied view replaced')",
 "require(type(observed)is dict and snapshot.files==observed,'prepared lexical observation map changed')")
assert sha(old_getter.encode())=='e2e383d4b9fe68838af79e585c3e126467cffd990c88bcf6611e0014536ecf54'
OLD={**B};exec(compile(old_getter,'<exact superseded getter e2e383d4>','exec'),OLD)
m,s=prepared();m._prepared_snapshot_observations=s.files;s.files.pop(normal)
yes('superseded getter witness admits omitted ordinary observation with aliased copy',lambda:check(OLD['prepared_snapshot'](m)is s))
no('successor getter refuses the exact superseded witness',lambda:B['prepared_snapshot'](m))
yes('full V4 production module is not exercised here',lambda:check('prepare'not in [n.name for n in ast.parse(raws['adapter']).body if isinstance(n,ast.FunctionDef)]))
print(json.dumps({'schema':'persistent_string_promotion_v4_adapter_closure_independent_source_checks_v1',
 'all_passed':True,'check_count':len(checks),'checks':checks,'source_pins':{str(p):h for p,h in PINNED.values()},
 'dictionary_fixture_scope':'fictional Snapshot accounting labels; fixed source digest labels are not actual-byte observations',
 'true_buffer_fixture_scope':'explicit fictional Python digest substitution in isolated adapter and helper namespaces only',
 'fictional_python_sha256':fictional_sha,'actual_python_bytes_read':False,'actual_alias_observed':False,
 'superseded_getter_sha256':sha(old_getter.encode()),'superseded_getter_text':old_getter,
 'full_v4_prepare_materialize_or_gate_executed':False,'source_only':True,'execution_authorization':False,
 'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False},indent=2,sort_keys=True))
