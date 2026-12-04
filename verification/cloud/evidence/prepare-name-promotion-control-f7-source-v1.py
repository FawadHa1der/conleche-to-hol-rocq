"""Freeze F7 source and an additive finite-path plan; never invokes proof tools."""
import copy
import datetime
import hashlib
import importlib.util
import json
from pathlib import Path
import re

ROOT=Path('/workspace/conleche-to-hol-rocq')
CLOUD=ROOT/'verification/cloud'
GENERATED=Path('/workspace/.proof-native/linux-generated')
UPSTREAM=Path('/workspace/upstream-con-agua')
DEST=CLOUD/'evidence/name-promotion-control-f7-source-v1'
SCOPE=CLOUD/'NAME_PROMOTION_CONTROL_F7_SOURCE_SCOPE_V1.md'
AUDITOR=CLOUD/'evidence/audit-name-promotion-control-f7-literals-v1.py'
PLAN=CLOUD/'name-promotion-control-f7-linux-dependencies-v1.json'
PINS=CLOUD/'name-promotion-control-f7-linux-source-pins-v1.json'
PREP=CLOUD/'name-promotion-control-f7-source-preparation-v1.json'
NAMES=['AguaLArenaNamePromotionControl','AguaLArenaNamePromotionPutTrace',
       'AguaLArenaNamePromotionOuterTrace','AguaLArenaNamePromotionArmTrace','AguaLArenaNamePromotionSavedCalls']
controls={}


def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def allowed(path):
    p=Path(path)
    return (p.is_relative_to(ROOT)and p.suffix in {'.v','.py','.json','.md','.lean','.txt','.diff','.patch'})or \
           (p.is_relative_to(UPSTREAM)and p.suffix=='.lean')or(p.parent==GENERATED and p.suffix=='.v')
def bind(path,expected=None):
    p=Path(path)
    if not p.is_absolute():p=ROOT/p
    assert allowed(p),p
    actual=sha(p)
    assert expected is None or actual==expected,(p,expected,actual)
    assert str(p)not in controls or controls[str(p)]==actual,p
    controls[str(p)]=actual
    return p
def read(path,expected=None):return json.loads(bind(path,expected).read_bytes())
def ref(path):return {'path':str(path),'sha256':sha(path)}
def raw_write(path,data):
    with path.open('xb')as out:out.write(data)
def write(path,row):raw_write(path,(json.dumps(row,indent=2,sort_keys=True)+'\n').encode())
def module(path,name):
    spec=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m


def main():
    for p in (DEST,PLAN,PINS,PREP):assert not p.exists()and not p.is_symlink(),p
    root=read(CLOUD/'name-promotion-recursion-f6-root-source-review-v1.json',
              '1523d8c9b508257f5826b34bbed67dea5784eb8386529dab1fd3dea2f37f6ae7')
    assert root['checked_inputs']==len(root['checked_files'])==1095
    assert root['next_source_authorization']['F8_F9_authorized']is False
    for path,expected in root['checked_files'].items():bind(path,expected)
    for p in (Path(__file__),SCOPE,AUDITOR,ROOT/'verification/check_rocq_tokens.py',
              CLOUD/'rocq_dependencies.py',CLOUD/'evidence/audit-name-promotion-reader-f5-literals-v1.py',
              UPSTREAM/'ConAgua/Arena/Promote.lean'):
        bind(p)
    development=CLOUD/'evidence/name-promotion-control-f7-development-v1'
    for name in ('draft1-AguaLArenaNamePromotionControl.v','draft1-source-balance-observation.json',
                 'full-literal-audit-v1.json','draft1-prepare-name-promotion-control-f7-source-v1.py',
                 'draft1-preparation-failure.json'):
        bind(development/name)
    base=read(CLOUD/'name-promotion-recursion-f6-linux-dependencies-v1.json',
              '771467b4c577642566a8c5de150f3771f7766a0e7ff38bf4cfb1f6b062e3e9f6')
    basepins=read(CLOUD/'name-promotion-recursion-f6-linux-source-pins-v1.json',
                  'b6f46c40cd3051c7a9342cf12ab33d9f0b157595f7b823f11f48bf5ff719de01')
    assert base['module_count']==865 and basepins=={n:r['sha256']for n,r in base['modules'].items()}
    deps=module(CLOUD/'rocq_dependencies.py','f7_source_dependencies')
    scanner=module(ROOT/'verification/check_rocq_tokens.py','f7_source_tokens')
    rows=copy.deepcopy(base['modules']);added=[]
    def add(name):
        if name in rows:return
        path=(GENERATED if name=='AguaCheckerSourcePart042'else ROOT/'rocq')/(name+'.v')
        assert path.is_file()and not path.is_symlink(),path
        if name=='AguaCheckerSourcePart042':bind(path,root['checked_files'][str(path)])
        imports=deps.imports(path)
        rows[name]={'path':str(path.relative_to(ROOT))if path.is_relative_to(ROOT)else str(path),
                    'sha256':sha(path),'imports':imports}
        if name not in NAMES:added.append(name)
        for dependency in imports:add(dependency)
    for name in NAMES:assert name not in rows;add(name)
    targets=base['targets']+NAMES;order=[];active=set();seen=set()
    def visit(name):
        if name in seen:return
        assert name not in active;active.add(name)
        for dependency in rows[name]['imports']:visit(dependency)
        active.remove(name);seen.add(name);order.append(name)
    for target in targets:visit(target)
    assert order[:865]==base['order']
    assert all(rows[n]==row for n,row in base['modules'].items())
    assert [n for n in order if n in NAMES]==NAMES
    assert added==['AguaCheckerSourcePart042'],added
    assert len(order)==len(rows)==871
    plan={**{k:v for k,v in base.items()if k not in ('module_count','modules','order','targets')},
          'module_count':len(order),'modules':rows,'order':order,'targets':targets}
    before={};seen=set()
    for name in order:
        row=rows[name];p=Path(row['path'])
        if not p.is_absolute():p=ROOT/p
        assert allowed(p)and p.suffix=='.v'and sha(p)==row['sha256']
        assert deps.imports(p)==row['imports']and set(row['imports'])<=seen,name
        seen.add(name);before[str(p)]=row['sha256']
    sources={}
    for name in NAMES:
        path=ROOT/'rocq'/(name+'.v');text=path.read_text();clean=deps.uncomment(text)
        assert not scanner.forbidden_tokens(text),name
        stack=[]
        for token in clean:
            if token in '([{':stack.append(token)
            elif token in ')]}':assert stack and stack.pop()=='([{'[')]}'.index(token)],name
        assert not stack,name
        statements=re.findall(r'(?m)^((?:Theorem|Lemma)\s+(\w+)\b.*?)(?=\nProof\.)',text,re.S)
        audits=re.findall(r'(?m)^Print Assumptions ([\w.]+)\.$',text)
        definitions=re.findall(r'(?m)^(Definition\s+(\w+)\b.*?\.)(?=\s*\n)',text,re.S)
        count=len(statements)
        assert clean.count('Proof.')==clean.count('Qed.')==count
        assert set(audits)=={name+'.'+n for statement,n in statements}and len(audits)==count
        sources[name]={'path':str(path),'sha256':sha(path),'line_count':len(text.splitlines()),
          'direct_imports':deps.imports(path),'proof_qed_pairs':count,'print_assumptions_targets':audits,
          'statements':{n:{'text':statement,'sha256':hashlib.sha256(statement.encode()).hexdigest()}for statement,n in statements},
          'transparent_definitions':{n:{'text':definition,'sha256':hashlib.sha256(definition.encode()).hexdigest()}for definition,n in definitions}}
    assert sum(r['line_count']for r in sources.values())==653
    assert sum(r['proof_qed_pairs']for r in sources.values())==23
    audit=module(AUDITOR,'f7_full_literal_context_audit').audit()
    assert len(audit['full_declarations'])==2
    assert all(d['full_declaration_ast_equal']for d in audit['full_declarations'])
    assert len(audit['successful_symbolic_source_paths']['AguaCheckerSourceFn1307'])==3
    assert len(audit['successful_symbolic_source_paths']['AguaCheckerSourceFn1347'])==3
    # Both previously approved repairs remain exact; no old source/map is retargeted.
    deltas=read(CLOUD/'evidence/name-promotion-recursion-f6-source-v1/source-deltas.json')
    for name,row in deltas['repairs'].items():
        old=bind(row['historical']['path'],row['historical']['sha256']).read_text()
        new=bind(row['current']['path'],row['current']['sha256']).read_text()
        a,b=(row['single_exact_replacement'][k]for k in ('before','after'))
        assert old.count(a)==1 and old.replace(a,b)==new,name
        assert rows[name]['sha256']==row['current']['sha256']
    controlbefore=dict(controls)
    DEST.mkdir(exist_ok=False);(DEST/'sources').mkdir()
    for name in NAMES:raw_write(DEST/'sources'/(name+'.v'),(ROOT/'rocq'/(name+'.v')).read_bytes())
    write(PLAN,plan);write(PINS,{n:r['sha256']for n,r in rows.items()})
    write(DEST/'closure-source-before.json',before);write(DEST/'bound-controls-before.json',controlbefore)
    write(DEST/'declaration-statements.json',sources);write(DEST/'full-literal-context-audit.json',audit)
    after={p:sha(p)for p in before};controlafter={p:sha(p)for p in controlbefore}
    assert before==after and controlbefore==controlafter
    write(DEST/'closure-source-after.json',after);write(DEST/'bound-controls-after.json',controlafter)
    edges=sum(len(r['imports'])for r in rows.values())
    preparation={'schema':'name_promotion_control_f7_source_preparation_v1',
      'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
      'status':'five_literal_control_source_modules_pending_independent_review_and_actual_proof_checks',
      'root_authorization':ref(CLOUD/'name-promotion-recursion-f6-root-source-review-v1.json'),
      'scope':ref(SCOPE),'preparation_script':ref(Path(__file__)),'literal_audit_script':ref(AUDITOR),
      'base865_plan':ref(CLOUD/'name-promotion-recursion-f6-linux-dependencies-v1.json'),
      'base865_pins':ref(CLOUD/'name-promotion-recursion-f6-linux-source-pins-v1.json'),
      'plan':ref(PLAN),'source_pins':ref(PINS),'source_statements_frozen':ref(DEST/'declaration-statements.json'),
      'full_literal_context_audit':ref(DEST/'full-literal-context-audit.json'),
      'sources':sources,'new_source_lines':653,'new_proof_scripts':23,'new_modules':5,
      'source_modules':len(order),'local_import_edges':edges,
      'added_new_modules_in_order':NAMES,'added_existing_prerequisites':added,
      'inherited_root_review_input_count':1095,'bound_control_count':len(controlbefore),
      'entire865_rows_order_targets_and_both_repairs_preserved':True,
      'all_old_frozen_sources_statements_and_plans_preserved':True,
      'all_source_and_bound_control_before_after_equal':True,
      'complete_literal_declarations_audited':['AguaCheckerSourceFn1347','AguaCheckerSourceFn1307'],
      'additional_exact_put_entry_context':'Fn1311: zero-found fresh block, nonzero-found skip, shared value tail; actual fresh signal retained.',
      'public_preconditions':['Exact relevant function declaration lookup(s)','Successful actual finite outer invocation'],
      'derived_conclusions':['Interpreter fuel is a successor and nested invoke events use its predecessor',
       'Source zero guard precedes persistence and yields exact nonwrapping word predecessor',
       'Exact raw returned lists, setLocs updates and caller-local restoration',
       'Complete persistent/memo-hit/miss outer control and all three arm paths',
       'Checked readers and actual guards; saved pre-child string/numeric local values',
       'Fresh second probe in successor state supplies both put flag and slot',
       'Both actual put entry branches, without assuming fresh-block correctness',
       'Anonymous path imposes no positive source fuel guard'],
      'excluded_claims':['No F8 simultaneous semantic induction or F9 implementation',
       'No semantic recursive callback, guessed post-store, final WF or denotation premise',
       'No arbitrary child return arity assumption','No totality, physical frame, pool-slice, clear/reset or synchronized four-store result',
       'No exact AM/error or native/HOL/x64/ABI/ISA correspondence'],
      'development_observation':'Unfrozen Control delimiter and generated Part042 closure-resolution errors were caught and repaired before freeze; exact drafts/observations retained, no proof tool ran.',
      'actual_coqdep_comparison_performed':False,'compiler_kernel_hol_or_native_executed':False,
      'live_build_object_toolprefix_or_process_read':False,'source_directory_walk_performed':False,
      'only_external_reads':'Finite pinned generated .v and upstream .lean source paths.',
      'existing_sources_edited_by_this_task':False,'proof_lock_acquired':False,'archive_created':False,
      'child_delegation_performed':False,'commit_created':False,'F8_F9_authorized':False,
      'execution_authorization':False,'ready':False,'proof_acceptance':False,'full_port_complete':False}
    write(PREP,preparation)
    files=[Path(__file__),AUDITOR,SCOPE,PLAN,PINS,PREP,
      *[DEST/'sources'/(n+'.v')for n in NAMES],
      *[DEST/n for n in ['closure-source-before.json','closure-source-after.json','bound-controls-before.json',
                         'bound-controls-after.json','declaration-statements.json','full-literal-context-audit.json']]]
    write(DEST/'manifest.json',{'schema':'name_promotion_control_f7_source_freeze_v1',
      'files':{str(p.relative_to(ROOT)):sha(p)for p in files},'source_modules':len(order),
      'new_source_lines':653,'new_proof_scripts':23,'local_import_edges':edges,
      'proof_tools_executed':False,'execution_authorization':False,'ready':False,
      'proof_acceptance':False,'full_port_complete':False})
    for p in [*files,DEST/'manifest.json']:p.chmod(0o444)
    print(json.dumps({'preparation':ref(PREP),'manifest':ref(DEST/'manifest.json'),
                     'plan':ref(PLAN),'pins':ref(PINS),'new_modules':5,'new_source_lines':653,
                     'new_proof_scripts':23,'source_modules':len(order),'local_import_edges':edges,
                     'bound_controls':len(controlbefore),'proof_tools_executed':False,'full_port_complete':False},sort_keys=True))


if __name__=='__main__':main()
