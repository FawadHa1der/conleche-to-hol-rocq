"""Bounded static source review only; never imports or executes reviewed sources."""
import ast
import builtins
import datetime
import hashlib
import json
from pathlib import Path
import stat
import symtable

R = Path('/workspace/conleche-to-hol-rocq')
C = R/'verification/cloud'
E = C/'evidence'
OUT = E/'persistent-string-promotion-final-absence-independent-v5/helper-compatibility'
LIMIT = 16*2**20
EXPECTED = {
 'collector_v5': (E/'persistent-string-promotion-final-absence-source-v5/collector.py', 'ac781ea80976f633c626eb8e9371ef618e73bf634cb5a9cc926ad2221f6f8ae4'),
 'collector_v4': (E/'persistent-string-promotion-final-absence-source-v4/collector.py', 'cecf77a5c19514a657fbd269d818f19d56fd7393510bebd78595c3dc68541b20'),
 'recovery_v10': (E/'persistent-string-promotion-recovery-gate-source-v10/recovery_operational_v10.py', '424a4e0f78b1c93a16caa74087af226ab4819a2df175763dfd1c9c3ff2ff3685'),
 'recovery_v11': (E/'persistent-string-promotion-recovery-gate-source-v11/recovery_operational_v11.py', 'df8bb6ce5aeab71a49c9ce675f7655a7e1bf6d791cb016cecddc7298585d56b1'),
 'outer': (E/'hol-remaining100-success-portable-outer-source-v2/launcher.py', 'cb31fb0263a0e8b24e2d5c65227a7de9fbbfea5a42636210b41889c73c829780'),
 'worker': (E/'hol-remaining100-success-portable-source-v2/worker.py', '7168d6004360732d37a0f91d2bc3fab5d7e97e53816bb30b88aef0118d5ecab2'),
 'guard': (E/'guard-hol-remaining100-completed-audit-v3.py', '78662532b88691c4624dbd4f79e421cf3078fb819d2d102100dd5e5a4738d902'),
 'runner': (C/'linux_job.py', 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'),
 'legacy': (E/'launch-persistent-string-promotion-actual-v6.py', '15c8c5b4d9881ca6c3dbc00edd88b71ef993608a48a97ad8e7101fb19a6afc42'),
}
checks = []
def need(value, name):
    if not value: raise AssertionError(name)
    checks.append(name)

def encode(value):
    return (json.dumps(value, indent=2, sort_keys=True, allow_nan=False)+'\n').encode()

raws, trees, tables, checked = {}, {}, {}, {}
for label, (path, sha) in EXPECTED.items():
    before=path.lstat()
    need(stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and path.resolve(strict=True)==path,
         label+': canonical single-link source')
    need(0 < before.st_size <= LIMIT, label+': source under metadata cap')
    raw=path.read_bytes()
    after=path.lstat()
    fields=('st_dev','st_ino','st_mode','st_nlink','st_size','st_mtime_ns','st_ctime_ns')
    need(all(getattr(before,x)==getattr(after,x) for x in fields) and len(raw)==before.st_size,
         label+': source identity stable')
    need(hashlib.sha256(raw).hexdigest()==sha, label+': exact expected source digest')
    raws[label]=raw.decode('utf-8')
    trees[label]=ast.parse(raw, filename=str(path))
    tables[label]=symtable.symtable(raw.decode('utf-8'),str(path),'exec')
    checked[str(path)]=sha

def functions(label):
    result={}
    for node in trees[label].body:
        if isinstance(node,(ast.FunctionDef,ast.ClassDef)):
            result.setdefault(node.name,[]).append(node)
    return result

def one(label,name):
    nodes=functions(label).get(name,[])
    need(len(nodes)==1, label+': unique definition '+name)
    return nodes[0]

def segment(label,node):
    return ast.get_source_segment(raws[label],node).encode('utf-8')

def globals_for(label,name):
    matches=[t for t in tables[label].get_children() if t.get_name()==name]
    need(len(matches)==1, label+': unique symbol table '+name)
    out=set()
    def walk(table):
        out.update(s.get_name() for s in table.get_symbols() if s.is_global() and s.is_referenced())
        for child in table.get_children(): walk(child)
    walk(matches[0]); return out

def subscriptions(tree, name):
    values=[]
    for n in ast.walk(tree):
        if isinstance(n,ast.Subscript) and isinstance(n.value,ast.Name) and n.value.id==name:
            need(isinstance(n.slice,ast.Constant) and type(n.slice.value)is str,
                 name+': no dynamic subscription')
            values.append(n.slice.value)
    return set(values)

direct=subscriptions(trees['collector_v5'],'recovery')
need(direct=={'exact','same','utc','ref','flags','validate_absence'},'six direct collector recovery lookups')
closure=set(direct)
while True:
    enlarged=closure | set().union(*(globals_for('recovery_v10',name)&set(functions('recovery_v10')) for name in closure))
    if enlarged==closure:break
    closure=enlarged
need(closure=={'need','exact','same','utc','ref','flags','validate_absence'},'exact seven utility transitive closure')
utility_rows={}
for name in sorted(closure):
    old=one('recovery_v10',name);new=one('recovery_v11',name)
    oldraw,newraw=segment('recovery_v10',old),segment('recovery_v11',new)
    need(oldraw==newraw,name+': exact definition bytes conserved V10 to V11')
    need(ast.dump(old,include_attributes=False)==ast.dump(new,include_attributes=False),
         name+': complete definition AST conserved V10 to V11')
    dependencies=globals_for('recovery_v10',name)
    need(dependencies==globals_for('recovery_v11',name),name+': global dependency symbols conserved')
    need(not old.decorator_list and not new.decorator_list,name+': no decorators')
    utility_rows[name]={'definition_sha256':hashlib.sha256(oldraw).hexdigest(),
        'definition_bytes':len(oldraw),'v10_line':old.lineno,'v11_line':new.lineno,
        'bytes_equal':True,'ast_equal':True,'module_function_dependencies':sorted(dependencies&closure),
        'standard_library_dependencies':sorted(dependencies&{'datetime','Path','re'}),
        'builtin_dependencies':sorted(dependencies&set(dir(builtins)))}
    need(dependencies <= closure|{'datetime','Path','re'}|set(dir(builtins)),name+': no undeclared global dependency')
    need(not any(isinstance(n,(ast.Global,ast.Nonlocal,ast.Import,ast.ImportFrom)) for n in ast.walk(old)),
         name+': no global mutation or dynamic import statements')

for label in ('recovery_v10','recovery_v11'):
    imports={}
    for n in trees[label].body:
        if isinstance(n,ast.Import):
            for a in n.names:imports[a.asname or a.name]=a.name
        elif isinstance(n,ast.ImportFrom):
            for a in n.names:imports[a.asname or a.name]=n.module+'.'+a.name
    need({k:imports[k] for k in ('datetime','Path','re')}==
         {'datetime':'datetime','Path':'pathlib.PurePosixPath','re':'re'},label+': identical pure utility module imports')
    for n in trees[label].body:
        if isinstance(n,(ast.Assign,ast.AnnAssign,ast.AugAssign)):
            targets=n.targets if isinstance(n,ast.Assign) else [n.target]
            assigned={q.id for t in targets for q in ast.walk(t) if isinstance(q,ast.Name)}
            need(not assigned & (closure|{'datetime','Path','re'}),label+': utility names never rebound at line '+str(n.lineno))

loader_old=one('collector_v4','load_sources');loader_new=one('collector_v5','load_sources')
need(segment('collector_v4',loader_old)==segment('collector_v5',loader_new),'V4 to V5 loader bytes exactly conserved')
need(ast.dump(loader_old,include_attributes=False)==ast.dump(loader_new,include_attributes=False),'V4 to V5 loader AST exactly conserved')

def constant_env(label):
    env={}
    def value(n):
        if isinstance(n,ast.Constant):return n.value
        if isinstance(n,ast.Name):return env[n.id]
        if isinstance(n,ast.BinOp) and isinstance(n.op,(ast.Div,ast.Add)):
            a,b=value(n.left),value(n.right)
            return a/b if isinstance(n.op,ast.Div) else a+b
        if isinstance(n,(ast.List,ast.Tuple)):
            vals=[value(x) for x in n.elts];return tuple(vals) if isinstance(n,ast.Tuple) else vals
        if isinstance(n,ast.Dict):return {value(k):value(v) for k,v in zip(n.keys,n.values)}
        if isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id in ('Path','str') and len(n.args)==1 and not n.keywords:
            return {'Path':Path,'str':str}[n.func.id](value(n.args[0]))
        raise ValueError('nonliteral assignment')
    for node in trees[label].body:
        if isinstance(node,ast.Assign) and len(node.targets)==1 and isinstance(node.targets[0],ast.Name):
            try:env[node.targets[0].id]=value(node.value)
            except (ValueError,KeyError,TypeError):pass
    return env

v5=constant_env('collector_v5');v4=constant_env('collector_v4');outer=constant_env('outer')
expected_pins={str(EXPECTED[k][0]):EXPECTED[k][1] for k in ('outer','recovery_v10','legacy','worker','guard','runner')}
need(v5['SOURCE_PINS']==v4['SOURCE_PINS']==expected_pins,'exact six source pins conserved and physically source-hashed')
for name,label in (('OUTER','outer'),('RECOVERY','recovery_v10'),('LEGACY','legacy')):
    need((v5[name],v5[name+'_SHA'])==EXPECTED[label],'collector path and digest '+name)
for name,label in (('WORKER','worker'),('GUARD','guard'),('RUNNER','runner')):
    need((outer[name],outer[name+'_SHA'])==EXPECTED[label],'outer helper path and digest '+name)

helpernode=one('outer','helpers')
expected_selections={
 'WORKER':('need','same','strict_json','lexical','ancestors','stat_identity','opened','row','file_bytes'),
 'GUARD':('require','integer','leader','identity_key','parse_observation','GroupScanRefusal','parse_fresh_proc_stat','scan_groups','utc','timestamp'),
 'RUNNER':('memory_sample',),
}
selection_rows={}
for call in (n for n in ast.walk(helpernode) if isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id=='selected'):
    need(len(call.args)==4 and isinstance(call.args[0],ast.Call) and isinstance(call.args[0].func,ast.Name)
         and call.args[0].func.id=='checked','outer selection source authenticated before selecting AST')
    label=call.args[1].id
    names=ast.literal_eval(call.args[2])
    need(names==expected_selections[label] and isinstance(call.args[0].args[0],ast.Name)
         and call.args[0].args[0].id==label and call.args[0].args[1].id==label+'_SHA','exact outer helper selection '+label)
    sourcekey={'WORKER':'worker','GUARD':'guard','RUNNER':'runner'}[label]
    selection_rows[label]={'source':{'path':str(EXPECTED[sourcekey][0]),'sha256':EXPECTED[sourcekey][1]},
        'definitions':{name:hashlib.sha256(segment(sourcekey,one(sourcekey,name))).hexdigest() for name in names}}
need(set(selection_rows)==set(expected_selections),'all three outer helper selection routes present')
legacy_names=('require','integer','timestamp','parse_proc_stat','validate_leader','leader_union','exact_leaders','validate_absence','false_flags')
loader_assigns={n.targets[0].id:n.value for n in loader_new.body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
need(ast.literal_eval(loader_assigns['names'])==legacy_names,'exact nine selected legacy definitions')
legacy_rows={name:hashlib.sha256(segment('legacy',one('legacy',name))).hexdigest() for name in legacy_names}
need(subscriptions(one('recovery_v10','validate_absence'),'legacy')=={'exact_leaders','validate_absence'},'recovery absence uses only two selected legacy validators')
need(subscriptions(trees['collector_v5'],'h')=={'strict_json','scan_groups','GroupScanRefusal','parse_fresh_proc_stat'},'exact four outer-helper collector lookups')
need(not any(isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id=='memory_sample' for n in ast.walk(helpernode)),
     'outer helpers selects memory_sample without calling it')
need(not any(isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id in ('scan_groups','main','run') for n in ast.walk(helpernode)),
     'outer helpers does not invoke scanner or production entry point')

# Static eager-expression audit: parse reviewed modules, never evaluate their AST.
def eager_expr(n):
    if isinstance(n,(ast.Constant,ast.Name)):return True
    if isinstance(n,(ast.Tuple,ast.List,ast.Set)):return all(eager_expr(x) for x in n.elts)
    if isinstance(n,ast.Dict):return all(k is not None and eager_expr(k) and eager_expr(v) for k,v in zip(n.keys,n.values))
    if isinstance(n,ast.BinOp):return isinstance(n.op,(ast.Add,ast.Div,ast.Mult,ast.Pow)) and eager_expr(n.left) and eager_expr(n.right)
    if isinstance(n,ast.UnaryOp):return isinstance(n.op,(ast.USub,ast.UAdd)) and eager_expr(n.operand)
    if isinstance(n,ast.Call):
        if isinstance(n.func,ast.Name) and n.func.id in ('Path','set'):
            return not n.keywords and all(eager_expr(x) for x in n.args)
        if isinstance(n.func,ast.Attribute) and n.func.attr=='split' and isinstance(n.func.value,ast.Constant) and type(n.func.value.value)is str:
            return not n.keywords and all(eager_expr(x) for x in n.args)
    return False

def eager_stmt(n):
    if isinstance(n,(ast.Import,ast.ImportFrom)):return True
    if isinstance(n,ast.Expr):return isinstance(n.value,ast.Constant) and type(n.value.value)is str
    if isinstance(n,ast.Assign):return eager_expr(n.value)
    if isinstance(n,ast.FunctionDef):return not n.decorator_list and all(eager_expr(x) for x in n.args.defaults+n.args.kw_defaults if x is not None)
    if isinstance(n,ast.ClassDef):return not n.decorator_list and all(eager_expr(x) for x in n.bases) and all(eager_stmt(x) for x in n.body)
    if isinstance(n,ast.If):
        return ast.dump(n.test,include_attributes=False)==ast.dump(ast.parse("__name__ == '__main__'",mode='eval').body,include_attributes=False) and not n.orelse
    return False

for label in ('outer','recovery_v10','recovery_v11'):
    need(all(eager_stmt(n) for n in trees[label].body),label+': no eager file reads, scan, dispatch or custom calls at module scope')
need(isinstance(loader_assigns['outer'],ast.Dict) and ast.literal_eval(loader_assigns['outer'].values[0])=='_checked_absence_outer',
     'outer loader uses non-main module name')
need(isinstance(loader_assigns['recovery'],ast.Dict) and ast.literal_eval(loader_assigns['recovery'].values[0])=='_checked_absence_recovery',
     'recovery loader uses non-main module name')
need(all(isinstance(n,ast.FunctionDef) and eager_stmt(n) for n in [one('outer','require'),one('outer','checked')]),
     'bootstrap exact two definitions have no eager side effects')

result={'schema':'persistent_string_promotion_final_absence_v5_helper_compatibility_review_v1',
 'reviewer':'history_union_peer','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'scope':'Bounded static source hashing, exact byte/AST compatibility, loader provenance and selected dependency review only.',
 'helper_compatibility_passed':True,'blocking_findings':[],
 'checked_files':dict(sorted(checked.items())),'check_count':len(checks),'checks':checks,
 'direct_recovery_lookups':sorted(direct),'complete_recovery_utility_closure':sorted(closure),
 'utility_comparison':utility_rows,'loader_definition_sha256':hashlib.sha256(segment('collector_v5',loader_new)).hexdigest(),
 'loader_v4_v5_bytes_equal':True,'loader_v4_v5_ast_equal':True,
 'collector_source_pins':expected_pins,'outer_selected_helpers':selection_rows,'selected_legacy_definition_sha256':legacy_rows,
 'provenance_notes':[
   'V5 intentionally loads full hash-pinned V10 recovery source; only its six direct utilities and transitive need are used. All seven definitions, imports and dependency symbols match V11 exactly.',
   'Outer bootstrap bytes are SHA256 checked before require/checked AST compilation; canonical checked then rereads outer before full source compilation. Checked enforces canonical regular single-link paths, stable file/ancestor identities and exact final digest.',
   'Outer helpers authenticates worker, guard and runner before selecting exactly 20 definitions. Runner memory_sample is defined but never invoked by helpers or collector.',
   'Legacy full bytes are checked before exactly nine AST definitions are selected; re, datetime and the identical recovery same utility are injected. Legacy scan_groups and main are not selected.',
   'Full outer/recovery modules use non-main names. Static eager-expression audit finds only imports, inert constants, definitions and disabled main guards; no source-loader process scan or production dispatch.',
   'Recovery validate_absence delegates to selected legacy exact_leaders and validate_absence and uses only the identical seven-utility closure. No V11 history adapter is invoked by the collector.',
   'Collector activation requires its own digest plus all six source pins in root checked_files. Root activation/preparation and runtime absence observations are outside this supporting source review.'
 ],
 'target_sources_executed':False,'load_sources_invoked':False,'process_scan_performed':False,
 'proc_access_performed':False,'actual_preparation_performed':False,'gate_issued':False,
 'compiler_launch_authorized':False,'physical_identity_or_current_absence_observed':False,
 'proof_acceptance':False,'full_port_complete':False}
raw=encode(result)
with (OUT/'review.json').open('xb') as f:f.write(raw)
print(json.dumps({'review':{'path':str(OUT/'review.json'),'sha256':hashlib.sha256(raw).hexdigest()},
 'check_count':len(checks),'source_count':len(checked),'helper_compatibility_passed':True,'full_port_complete':False},sort_keys=True))
