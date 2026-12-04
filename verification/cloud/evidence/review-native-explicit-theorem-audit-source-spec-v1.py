"""Independent retained-source, provenance and pure grammar/graph review.

No actual Git, network, compiler, Lean, artifact, provider, process or lock use.
Author fixture helpers are not treated as a completed transport/audit consumer.
"""
import contextlib
import copy
import fcntl
import hashlib
import io
import itertools
import json
import math
import os
from pathlib import Path
import re
import socket
import subprocess
import sys
import types
from unittest.mock import patch

R=Path('/workspace/conleche-to-hol-rocq')
C=R/'verification/cloud'
P=C/'evidence/native-explicit-theorem-audit-source-v1'
OUT=C/'evidence/native-explicit-theorem-audit-independent-source-review-v1'
READS={};CASES=[];DENIED=[]

def require(ok,why):
    if not ok:raise ValueError(why)

def sha(raw):return hashlib.sha256(raw).hexdigest()

def read(path,expected=None):
    require(path.is_relative_to(C) and path.resolve()==path,'repository-only retained path')
    f=lambda s:[s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns]
    before=f(path.stat());raw=path.read_bytes()
    require(f(path.stat())==before and before[3]==1,'retained source identity')
    digest=sha(raw);require(expected is None or digest==expected,'digest mismatch '+str(path))
    row={'sha256':digest,'bytes':len(raw),'identity':before}
    require(str(path) not in READS or READS[str(path)]==row,'retained input changed')
    READS[str(path)]=row
    return raw

def strict(raw):
    def pairs(xs):
        d={}
        for k,v in xs:require(k not in d,'duplicate key');d[k]=v
        return d
    def number(s):
        v=float(s);require(math.isfinite(v),'nonfinite parsed number');return v
    return json.loads(raw,object_pairs_hook=pairs,parse_float=number,
        parse_constant=lambda s: (_ for _ in ()).throw(ValueError(s)))

def case(name,fn,reject=False):
    try:fn()
    except (ValueError,KeyError,TypeError,IndexError) as e:
        require(reject,'unexpected fixture rejection: '+name+': '+str(e))
        CASES.append(dict(name=name,result='rejected',error=type(e).__name__))
    else:
        require(not reject,'negative fixture accepted: '+name)
        CASES.append(dict(name=name,result='passed'))

def no(name):
    def denied(*a,**kw):
        DENIED.append(name);raise RuntimeError('forbidden actual operation '+name)
    return denied

@contextlib.contextmanager
def guard():
    names=['builtins.open','io.open','os.open','os.stat','os.lstat','os.listdir','os.scandir','os.walk','os.readlink',
        'os.mkdir','os.makedirs','os.unlink','os.rename','os.replace','os.chmod',
        'subprocess.Popen','subprocess.run','subprocess.call','subprocess.check_call','subprocess.check_output',
        'os.system','os.fork','os.posix_spawn','os.kill','os.killpg','os.waitpid',
        'fcntl.flock','fcntl.lockf','socket.socket','socket.create_connection']
    with contextlib.ExitStack() as stack:
        for n in names:stack.enter_context(patch(n,side_effect=no(n)))
        yield

def git_oid(kind,raw):
    return hashlib.sha1(kind.encode()+b' '+str(len(raw)).encode()+b'\x00'+raw).hexdigest()

def tree_entries(raw):
    rows=[];i=0
    while i<len(raw):
        space=raw.index(b' ',i);nul=raw.index(b'\x00',space)
        require(nul+21<=len(raw),'truncated Git tree')
        rows.append(dict(mode=raw[i:space].decode('ascii'),name=raw[space+1:nul].decode('utf-8'),oid=raw[nul+1:nul+21].hex()))
        i=nul+21
    require(len({r['name'] for r in rows})==len(rows),'duplicate Git tree name')
    return rows

def check_git(record,commit_raw):
    require(git_oid('commit',commit_raw)==record['commit'],'retained commit object identity')
    require(sha(commit_raw)==record['commit_raw_sha256'],'commit SHA256')
    root=commit_raw.splitlines()[0].decode().removeprefix('tree ')
    require(root==record['root_tree'],'root tree')
    path=record['file']['git_path'].split('/');expected=root
    require(len(record['tree_chain'])==len(path),'complete tree path')
    for component,row in zip(path,record['tree_chain']):
        raw=bytes.fromhex(row['raw_hex']);require(git_oid('tree',raw)==row['oid']==expected,'tree identity')
        chosen=[r for r in tree_entries(raw) if r['name']==component]
        require(len(chosen)==1 and chosen[0]==row['selected_entry'],'selected tree edge')
        expected=chosen[0]['oid']
    file=record['file'];blob=read(Path(file['snapshot']),file['sha256'])
    require(len(blob)==file['bytes'] and git_oid('blob',blob)==file['git_blob']==expected,'exact blob')
    return dict(commit=record['commit'],path=file['git_path'],root_tree=root,blob=expected,sha256=sha(blob))

def independent_cases(m):
    n=lambda s:m.name(s)
    prop=['sort',['zero']];w=n('w');v=n('v')
    con=lambda s:['const',n(s),[]]
    def theorem(name,value):return ['thmInfo',dict(name=n(name),levelParams=[],type=prop,value=value,all=[n(name)])]
    def axiom(name):return ['axiomInfo',dict(name=n(name),levelParams=[],type=prop,isUnsafe=False)]
    def definition(name,value):return ['defnInfo',dict(name=n(name),levelParams=[],type=prop,value=value,hints=['opaque'],safety='safe',all=[n(name)])]
    def eq(a,b,why):require(a==b,why)
    constants=[theorem('Root',con('A')),definition('A',['app',con('B'),con('X')]),definition('B',['app',con('A'),con('Y')]),axiom('X'),axiom('Y')]
    # Separate queue oracle over the explicitly specified fixture graph.
    explicit={'Root':['A'],'A':['B','X'],'B':['A','Y'],'X':[],'Y':[]}
    pending=['Root'];seen=set()
    while pending:
        x=pending.pop(0)
        if x not in seen:seen.add(x);pending.extend(explicit[x])
    expected_seen=sorted(m.key(n(x)) for x in seen)
    expected_axioms=sorted(m.key(n(x)) for x in ['X','Y'])
    for i,order in enumerate(itertools.permutations(constants[:3])):
        case('independent_cycle_queue_order_'+str(i),lambda order=order:eq(m.strict_graph(list(order)+constants[3:],[n('Root')]),
            dict(visited=expected_seen,axioms=expected_axioms,edges={m.key(n(k)):sorted(m.key(n(x)) for x in explicit[k]) for k in explicit}),'cycle graph mismatch'))
    for i in range(len(constants)):
        case('missing_reachable_node_'+str(i),lambda i=i:m.strict_graph(constants[:i]+constants[i+1:],[n('Root')]),True)
    case('missing_root',lambda:m.strict_graph(constants,[n('Unknown')]),True)
    case('duplicate_constant',lambda:m.strict_graph(constants+constants[:1],[n('Root')]),True)
    case('two_roots_complete_union',lambda:eq(m.strict_graph(constants,[n('A'),n('B')])['axioms'],expected_axioms,'root union'))
    metadata=[dict(key=n('Ghost'),value=['ofName',n('Ghost')])]
    case('metadata_name_not_logical_edge',lambda:eq(m.expr_refs(['mdata',metadata,prop]),[],'spurious edge'))
    case('projection_type_name_edge',lambda:eq(m.expr_refs(['proj',n('Parent'),'0',prop]),[n('Parent')],'projection edge'))
    rec=['recInfo',dict(name=n('Rec'),levelParams=[],type=prop,all=[],numParams='0',numIndices='0',numMotives='1',numMinors='1',
        rules=[dict(ctor=n('Ctor'),nfields='0',rhs=con('Hidden'))],k=False,isUnsafe=False)]
    ctor=['ctorInfo',dict(name=n('Ctor'),levelParams=[],type=prop,induct=n('Ind'),cidx='0',numParams='0',numFields='0',isUnsafe=False)]
    ind=['inductInfo',dict(name=n('Ind'),levelParams=[],type=prop,numParams='0',numIndices='0',all=[n('Ind')],ctors=[n('Ctor')],numNested='0',isRec=False,isUnsafe=False,isReflexive=False)]
    rows=[rec,ctor,ind,axiom('Hidden')]
    case('stock_recursor_excludes_rule_body',lambda:eq(m.strict_graph(rows,[n('Rec')])['axioms'],[],'stock rule edge'))
    case('expanded_recursor_includes_rule_and_ctor',lambda:eq(m.strict_graph(rows,[n('Rec')],True)['axioms'],[m.key(n('Hidden'))],'expanded rule lost'))
    case('expanded_missing_rule_dependency',lambda:m.strict_graph(rows[:-1],[n('Rec')],True),True)
    case('stock_inductive_constructor_edge',lambda:require(m.key(n('Ctor')) in m.strict_graph(rows,[n('Ind')])['visited'],'missing ctor'))
    quot=['quotInfo',dict(name=n('Q'),levelParams=[],type=con('Absent'),kind='type')]
    case('stock_quotient_no_type_recursion',lambda:eq(m.strict_graph([quot],[n('Q')])['visited'],[m.key(n('Q'))],'quot stock rule'))
    case('expanded_quotient_type_refusal',lambda:m.strict_graph([quot],[n('Q')],True),True)
    for bad in [True,0,1.0,'-0','01','+1','１','1\n','1e9']:
        case('canonical_nat_refusal_'+repr(bad),lambda bad=bad:m.validate('Nat',bad),True)
    for raw in ['{"x":0,"x":1}','{"x":NaN}','{"x":Infinity}','{"x":-Infinity}','{}{}',b'\xff']:
        case('JSON_refusal_'+repr(raw),lambda raw=raw:m.duplicate_safe_loads(raw),True)
    overflow=m.duplicate_safe_loads('1e999')
    require(math.isinf(overflow),'fixture helper boundary changed')
    case('overflow_float_structural_nat_refusal',lambda:m.validate('Nat',overflow),True)
    case('overflow_float_structural_bool_refusal',lambda:m.validate('Bool',overflow),True)
    case('overflow_float_canonical_encoder_refusal',lambda:m.canonical(overflow),True)
    for kind,value in [('String','\ud800'),('UInt32',str(2**32)),('Bool',0),('BinderInfo','unknown'),('Name',['str',['anonymous'],'x','extra'])]:
        case('structural_refusal_'+kind,lambda kind=kind,value=value:m.validate(kind,value),True)
    case('arbitrary_precision_Nat_string',lambda:m.validate('Nat','9'*5000))
    case('ordered_duplicate_metadata_allowed',lambda:m.validate('MData',metadata+metadata))
    for info in [axiom('Ax'),definition('Def',prop),theorem('Thm',prop),rec,ctor,ind,quot,
                 ['opaqueInfo',dict(name=n('O'),levelParams=[],type=prop,value=prop,isUnsafe=False,all=[n('O')])]]:
        case('all_constant_case_'+info[0],lambda info=info:m.validate('ConstantInfo',info))
        for field in list(info[1]):
            bad=copy.deepcopy(info);del bad[1][field]
            case('missing_field_'+info[0]+'_'+field,lambda bad=bad:m.validate('ConstantInfo',bad),True)
        bad=copy.deepcopy(info);bad[1]['extra']=False
        case('extra_field_'+info[0],lambda bad=bad:m.validate('ConstantInfo',bad),True)
    typ=['forallE',n('V'),['sort',['succ',['param',w]]],['forallE',n('inst'),prop,['bvar','1'],'instImplicit'],'default']
    rename=copy.deepcopy(typ);rename[1]=n('A');rename[3][1]=n('B')
    case('raw_distinct_alpha_equal',lambda:require(typ!=rename and m.alpha_type(typ,[w])==m.alpha_type(rename,[w]),'raw/alpha conflation'))
    for label,changed in [('visibility',lambda t:t[3].__setitem__(4,'default')),('index',lambda t:t[3].__setitem__(3,['bvar','0']))]:
        other=copy.deepcopy(typ);changed(other)
        case('alpha_preserves_'+label,lambda other=other:require(m.alpha_type(typ,[w])!=m.alpha_type(other,[w]),'alpha weakened'))
    case('alpha_preserves_metadata',lambda:require(m.alpha_type(['mdata',metadata,prop],[])!=m.alpha_type(['mdata',[],prop],[]),'metadata erased'))
    case('alpha_does_not_reduce_imax',lambda:require(m.alpha_type(['sort',['imax',['param',w],['zero']]],[w])!=m.alpha_type(prop,[w]),'defeq reduction performed'))
    for expr,params in [(['bvar','0'],[]),(['fvar',n('x')],[]),(['mvar',n('x')],[]),(['sort',['param',v]],[w]),(['sort',['mvar',w]],[w])]:
        case('open_expression_'+expr[0]+str(len(CASES)),lambda expr=expr,params=params:m.closed_expr(expr,params),True)
    case('duplicate_universe',lambda:m.alpha_type(typ,[w,w]),True)
    def alias(arity):
        body=['const',n('Original'),[['param',w]]]
        for i in reversed(range(arity)):body=['app',body,['bvar',str(i)]]
        for i in reversed(range(arity)):body=['lam',n('arg'+str(i)),prop,body,'instImplicit' if i==1 else 'default']
        return body
    for arity in [5,6]:
        body=alias(arity)
        case('exact_alias_'+str(arity),lambda body=body,arity=arity:m.verify_alias_application(body,n('Original'),w,arity))
        for label,orig,univ,count in [('original',n('Wrong'),w,arity),('universe',n('Original'),v,arity),('arity',n('Original'),w,arity-1)]:
            case('alias_refusal_'+str(arity)+'_'+label,lambda orig=orig,univ=univ,count=count,body=body:m.verify_alias_application(body,orig,univ,count),True)
        modified=copy.deepcopy(body);cur=modified
        for _ in range(arity):cur=cur[3]
        cur[2]=con('FixedPins')
        case('alias_specialized_argument_'+str(arity),lambda modified=modified,arity=arity:m.verify_alias_application(modified,n('Original'),w,arity),True)
        case('alias_wrapper_not_ignored_'+str(arity),lambda body=body,arity=arity:m.verify_alias_application(['mdata',[],body],n('Original'),w,arity),True)
    changed=alias(6);changed[2]=['sort',['succ',['zero']]];changed[4]='implicit'
    require(m.verify_alias_application(changed,n('Original'),w,6),'spine-only helper boundary changed')
    require(m.alpha_type(prop,[w])==m.alpha_type(prop,[w,v]),'alpha-only unused-universe boundary changed')
    return dict(overflow_decoder_is_not_closed_transport_consumer=True,
        alias_spine_helper_does_not_verify_domains_or_BinderInfo=True,
        alpha_expr_helper_does_not_enforce_exact_declared_universe_list=True,
        all_three_require_separate_frozen_spec_obligations_and_implementation=True)

def run():
    read(Path(__file__).resolve())
    spec=strict(read(C/'native-explicit-theorem-audit-source-spec-v1.json','961ff2200fd21fd41f28518c1e2384b37fdcbcf21f6b30f90c8f7a2ebb0dc527'))
    freeze=strict(read(P/'source-freeze.json','5100f0a513930b0980131cbe2eb7b13e4647ad232aadf1359e17bd2edc091f1b'))
    manifest=strict(read(P/'manifest.json','059bc049585fc5850cd870595e9505ed6ffde3fea45b8fdd8dd1f8425567419d'))
    for name,row in manifest['files'].items():require(len(read(R/name,row['sha256']))==row['bytes'],'manifest size')
    pins=strict(read(R/freeze['input_pins']['path'],freeze['input_pins']['sha256']))
    require(len(pins['files'])==freeze['input_pins']['file_count']==3343,'input count')
    for name,row in pins['files'].items():require(len(read(R/name,row['sha256']))==row['bytes'],'input size')
    anchors=strict(read(P/'source-anchors.json'))
    require(len(anchors['anchors'])==anchors['anchor_count']==65,'anchor count')
    for anchor in anchors['anchors']:
        raw=read(R/anchor['path'],anchor['source_sha256'])
        lines=raw.decode().splitlines(keepends=True)
        span=''.join(lines[anchor['first_line']-1:anchor['last_line']])
        require(span==anchor['text'] and sha(span.encode())==anchor['span_sha256'],'source span')
    candidate=read(R/spec['alias_candidate']['path'],spec['alias_candidate']['sha256']).decode()
    imports=re.findall(r'^import ([A-Za-z0-9_.]+)$',candidate,re.M)
    require(imports==spec['alias_candidate']['direct_imports'] and len(imports)==11,'exact import frame')
    require(not re.search(r'^module\b',candidate,re.M),'non-module audit root')
    require('universe w' in candidate and candidate.count('\ntheorem ')==2,'exact two aliases')
    required=[
      'theorem model_exists_checked (V : Type w) [inst : SetTheory V]\n    (pins : List NatOpPinSet) (ds : Array Declaration) (env : Env)\n    (accepted : checkDecls .verified pins ds = .ok env) :\n    Nonempty (Model V env) :=\n  @ConLeche.model_exists.{w} V inst pins ds env accepted',
      'theorem no_False_declaration_checked (V : Type w) [inst : SetTheory V]\n    (pins : List NatOpPinSet) (chunks : List ByteArray)\n    (h : jsonWithTheoremFalse chunks) :\n    ∃ e, (do\n      let pre ← builtinPreludeE\n      let r ← parseChunks chunks\n      let ds := preparePrelude pre r.decls\n      checkDecls .verified pins ds) = .error e :=\n  @ConLeche.no_False_declaration.{w} V inst pins chunks h']
    require(all(candidate.count(x)==1 for x in required),'literal independently typed alias statements')
    stripped=re.sub(r'/\-.*?\-/','',candidate,flags=re.S)
    require(not re.search(r'\b(sorry|axiom|unsafe|run_cmd|elab|initialize)\b|#eval|#print',stripped),'alias-only source boundary')
    commit=read(P/'git-selected-commit.txt')
    git=[check_git(strict(read(P/name)),commit) for name in ['git-cli-source-acquisition-v2.json','git-cli-helper-source-acquisition-v1.json']]
    source=read(P/'source_spec_model.py');testsource=read(P/'test_source_spec_model.py')
    with guard():
        m=types.ModuleType('source_spec_model');sys.modules[m.__name__]=m
        exec(compile(source,'<frozen source spec model>','exec'),m.__dict__)
        original={'__name__':'independent_author_fixture_replay'}
        exec(compile(testsource,'<frozen author fixtures>','exec'),original)
        require(len(original['results'])==120,'author fixture count')
        limits=independent_cases(m)
        require(not DENIED,'forbidden actual operation attempted')
    projection=read(C/'native-explicit-target-projection-source-v1.json','f4da4bd1bf1034304474fbc0c7821b2ea0b673a7b185595e369c2f021c5f7bc2')
    for path,row in list(READS.items()):read(Path(path),row['sha256'])
    OUT.mkdir(exist_ok=False)
    report=dict(schema='native_explicit_theorem_audit_independent_source_checks_v1',
        manifest_members=70,author_input_pins=3343,source_spans=65,checked_file_count=len(READS),checked_inputs=READS,
        candidate_imports=imports,candidate_non_module=True,alias_exact_statement_and_application_source=True,
        Git_commit_tree_blob_recomputed_from_retained_bytes=git,actual_Git_invocation=False,
        author_pure_fixtures_replayed=120,independent_cases=CASES,independent_case_count=len(CASES),
        partial_fixture_helper_limits=limits,all_inputs_unchanged=True,
        projection_freeze_unchanged_sha256=sha(projection),E7_successor_closure_required=True,
        actual_Lean_or_kernel_or_provider_or_artifact_or_network_operation=False,
        proof_acceptance=False,runtime_acceptance=False,execution_authorization=False,full_port_complete=False)
    raw=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode();(OUT/'checks.json').write_bytes(raw)
    print(json.dumps(dict(checked_files=len(READS),source_spans=65,author_cases=120,independent_cases=len(CASES),
        checks_sha256=sha(raw),helper_limits=limits),indent=2))

if __name__=='__main__':run()
