"""Independent finite retained-source B4 review. No proof or runtime tools."""
import ast
import copy
import hashlib
import json
import re
import stat
from pathlib import Path

ROOT=Path('/workspace/conleche-to-hol-rocq')
CLOUD=ROOT/'verification/cloud'
AUTHOR=CLOUD/'evidence/name-promotion-actual-context-f8b4-source-v1'
OUT=CLOUD/'evidence/name-promotion-actual-context-f8b4-independent-source-v1'
NEW='AguaLArenaNamePromotionActualContext'
READS={}

def require(value,message):
    if not value:raise ValueError(message)

def digest(raw):return hashlib.sha256(raw).hexdigest()

def read(path,expected=None):
    path=Path(path)
    require(path.is_absolute() and path.is_relative_to(ROOT) and path.resolve(strict=True)==path,'retained canonical repository path required')
    def identity():
        row=path.lstat()
        require(stat.S_ISREG(row.st_mode) and row.st_nlink==1,'regular single-link source required')
        return [row.st_dev,row.st_ino,row.st_mode,row.st_nlink,row.st_size,row.st_mtime_ns,row.st_ctime_ns]
    before=identity();raw=path.read_bytes();require(identity()==before,'changed retained input identity')
    row={'sha256':digest(raw),'bytes':len(raw),'identity':before}
    require(expected is None or row['sha256']==expected,'source digest differs: '+str(path))
    require(str(path) not in READS or READS[str(path)]==row,'input changed across review')
    READS[str(path)]=row
    return raw

def obj(path,expected=None):return json.loads(read(path,expected))
def compact(text):return re.sub(r'\s+','',text)

CONTEXT=[
 ('pn_context_wf','NPromotionWFAt hashes st rank'),
 ('pn_context_numbers','NStoreNumbersFit st'),
 ('pn_context_strings','NStoreStringsValid st'),
 ('pn_context_stores','NameStores(nStoreGraph st)m'),
 ('pn_context_slices','NameStringSlices m'),
 ('pn_context_pool','PoolOK m'),
 ('pn_context_physical','NamePromotionMemoPhysical m memo'),
 ('pn_context_sound','NamePromotionMemoSound st memo')]
CODE=[
 ('pn_code_outer','lookup p "promote_n"=Some AguaCheckerSourceFn1347'),
 ('pn_code_arm','lookup p "pn_arm"=Some AguaCheckerSourceFn1307'),
 ('pn_code_find','lookup p "pn_find"=Some AguaCheckerSourceFn1310'),
 ('pn_code_put','lookup p "pn_put"=Some AguaCheckerSourceFn1311'),
 ('pn_code_anon','lookup p "pi_nanon"=Some AguaCheckerSourceFn1280'),
 ('pn_code_number','lookup p "pi_nnum"=Some AguaCheckerSourceFn1281'),
 ('pn_code_string','lookup p "pi_nstr"=Some AguaCheckerSourceFn1282'),
 ('pn_code_copy','lookup p "pool_copy0"=Some AguaCheckerSourceFn1314'),
 ('pn_code_alloc','lookup p "pool_alloc0"=Some AguaCheckerSourceFn1312'),
 ('pn_code_anon_find','lookup p "nanon_find"=Some(exactNullaryFind 34)'),
 ('pn_code_anon_push','lookup p "nanon_push"=Some(exactNullaryPush 33 34(W 34)growth)'),
 ('pn_code_anon_intern','lookup p "intern_nanon"=Some(exactNullaryIntern "nanon_find" "nanon_push")'),
 ('pn_code_number_find','lookup p "nnum_find"=Some exactNumberFind'),
 ('pn_code_number_push','lookup p "nnum_push"=Some completeNumberPush'),
 ('pn_code_number_intern','lookup p "intern_nnum"=Some(exactNumberIntern "nnum_find" "nnum_push"(W 134217728)(W 2281701376))'),
 ('pn_code_hash','lookup p "lit_hash"=Some exactLitHash'),
 ('pn_code_equal','lookup p "limbs_eq"=Some exactLimbsEq'),
 ('pn_code_match','lookup p "nstr_match"=Some(exactNameStringMatch "limbs_eq")'),
 ('pn_code_string_find','lookup p "nstr_find"=Some(exactStringFind "nstr_match")'),
 ('pn_code_string_push','lookup p "nstr_push"=Some completeStringPush'),
 ('pn_code_string_intern','lookup p "intern_nstr"=Some(exactStringIntern "lit_hash" "nstr_find" "nstr_push"(W 67108864)(W 2214592512))'),
 ('pn_code_number_bases','WordBases(constructorSchema CNum)(W 134217728)(W 2281701376)'),
 ('pn_code_string_bases','WordBases(constructorSchema CStr)(W 67108864)(W 2214592512)')]
POST=[
 ('pn_interner_values','values=[encode result]'),
 ('pn_interner_locals','locals final=locals state'),
 ('pn_interner_checked','nPersistentInternChecked hashes st view=Some(result,after)'),
 ('pn_interner_context','PNContext hashes after(nPersistentInternRank st rank view)memo(heap final)'),
 ('pn_interner_extension','NPromotionExtension st rank after(nPersistentInternRank st rank view)'),
 ('pn_interner_persistent','persistent result=true'),
 ('pn_interner_view','nStoreView after result=Some view'),
 ('pn_interner_keep','PoolSlKeep(heap state)(heap final)'),
 ('pn_interner_flag','scratchFlag(heap final)=scratchFlag(heap state)')]

def record_fields(text,name):
    match=re.search(r'(?m)^Record '+re.escape(name)+r'\b[^\{]*\{([^}]*)\}\.',text)
    require(match is not None,'record missing '+name)
    rows=[]
    for entry in match[1].split(';'):
        label,separator,expression=entry.strip().partition(':')
        require(separator and re.fullmatch(r'[a-zA-Z_][a-zA-Z_0-9]*',label),'field syntax')
        rows.append((label,compact(expression)))
    require(len({r[0]for r in rows})==len(rows),'duplicate record field')
    return rows

def statements(text):
    rows={}
    for match in re.finditer(r'(?m)^(Record|Theorem) (\w+)\b',text):
        end=text.index('}.',match.end())+2 if match[1]=='Record' else text.index('Proof.',match.end())
        raw=text[match.start():end].strip()
        rows[match[2]]={'text':raw,'sha256':digest(raw.encode())}
    return rows

def validate_statements(text):
    for name,wanted in [('PNContext',CONTEXT),('PNCode',CODE),('PNInternerPost',POST)]:
        require(record_fields(text,name)==[(key,compact(value))for key,value in wanted],'exact approved record '+name)
    declarations=statements(text)
    expected={
      'pn_anon_context_success':'''Theorem pn_anon_context_success hashes st rank memo p growth totalFuel state values final :
 PNCode p growth -> PNContext hashes st rank memo(heap state) ->
 invoke p(exec p totalFuel)"pi_nanon"[]state=Ok(values,final) ->
 exists result after,PNInternerPost hashes st rank memo NAnonymous state values final result after.''',
      'pn_number_context_success':'''Theorem pn_number_context_success hashes st rank memo parent num p growth totalFuel state values final :
 PNCode p growth -> PNContext hashes st rank memo(heap state) -> NLive st parent -> persistent parent=true ->
 invoke p(exec p totalFuel)"pi_nnum"[encode parent;num]state=Ok(values,final) ->
 exists result after,PNInternerPost hashes st rank memo(numberQuery parent num)state values final result after.''',
      'pn_string_context_success':'''Theorem pn_string_context_success hashes st rank memo parent payload p growth totalFuel state offset length values final :
 PNCode p growth -> PNContext hashes st rank memo(heap state) -> NLive st parent -> persistent parent=true -> StringQuery(heap state)offset length payload ->
 invoke p(exec p totalFuel)"pi_nstr"[encode parent;offset;length]state=Ok(values,final) ->
 exists result after,PNInternerPost hashes st rank memo(NString parent payload)state values final result after.'''}
    require(set(declarations)=={'PNContext','PNCode','PNInternerPost'}|set(expected),'exact six declarations')
    for name,wanted in expected.items():require(compact(declarations[name]['text'])==compact(wanted),'exact initial/success premises '+name)
    return declarations

def validate_plan(plan,pins,base,sources,imports):
    rows=plan['modules'];order=plan['order']
    require(plan['module_count']==len(rows)==len(order)==875,'875 exact modules')
    require(len(set(order))==875 and set(order)==set(rows),'order bijection')
    require(set(rows)==set(base['modules'])|{NEW},'sole new source')
    require(order==base['order']+[NEW] and plan['targets']==base['targets']+[NEW],'exact conservative order/targets')
    for name,row in base['modules'].items():require(rows[name]==row,'old row changed '+name)
    require(pins=={name:row['sha256']for name,row in rows.items()},'complete pin map')
    for key in set(plan)-{'module_count','modules','order','targets'}:require(plan[key]==base[key],'inherited plan field')
    seen=set()
    for name in order:
        row=rows[name]
        require(digest(sources[name])==row['sha256'],'source pin '+name)
        require(imports(sources[name].decode())==row['imports'],'independent import reconstruction '+name)
        require(set(row['imports'])<=seen,'prerequisite order '+name);seen.add(name)
    pending=list(plan['targets']);closure=set()
    while pending:
        name=pending.pop()
        if name not in closure:closure.add(name);pending.extend(rows[name]['imports'])
    require(closure==set(rows),'complete target closure')

def main():
    read(Path(__file__).resolve())
    authorities=[
      ('name-promotion-actual-f8-root-design-review-v1.json','360d29624c6ca837f31958b660e0f5683292cd6be93f58a95a5399eca437271f'),
      ('name-promotion-actual-f8-independent-design-review-v1.json','e15a1bc08691e358094ac8108cd1ee2abe10e2b0cf28a64237b2b3c5eaa08fc2'),
      ('name-promotion-interner-memo-f8b1-root-source-review-v1.json','be7625969d01a8e4edf93554787e86c700c42ab032d8676ffeb1f9d2efe24ece'),
      ('name-promotion-arm-reads-f8b23-root-source-review-v1.json','eb06d6d8c5f55c2427a88a700aaa8e3c7f62b70bbcf47c55e4be15fc94f6b62f')]
    for name,expected in authorities:
        row=obj(CLOUD/name,expected)
        for path,value in row.get('checked_files',{}).items():read(Path(path),value)
    prior=obj(CLOUD/'name-promotion-arm-reads-f8b23-independent-source-review-v1.json','854fc7607483a233e86756e75c87118418415b6bad1c427db43889fb60dafa37')
    for path,value in prior['checked_files'].items():read(Path(path),value)
    prior_checks=obj(CLOUD/'evidence/name-promotion-arm-reads-f8b23-independent-source-v1/checks.json')
    for path,row in prior_checks['checked_inputs'].items():
        read(Path(path),row['sha256']);require(READS[path]['identity']==row['identity'],'retained B23 identity')
    parser=CLOUD/'evidence/review-name-promotion-interner-memo-f8b1-source-v1.py'
    tree=ast.parse(read(parser).decode())
    functions=[node for node in tree.body if isinstance(node,ast.FunctionDef)and node.name in {'mask','imports'}]
    require(len(functions)==2,'exact independent parser functions')
    namespace={'require':require,'re':re}
    exec(compile(ast.Module(body=functions,type_ignores=[]),'<pinned independent reviewer parser>','exec'),namespace)
    imports,mask=namespace['imports'],namespace['mask']
    manifest=obj(AUTHOR/'manifest.json','eead136a060be20130899daf5005769f5e4265d1545d18635f0f47b72238c6ae')
    for path,value in manifest['files'].items():read(Path(path),value)
    prep=obj(CLOUD/'name-promotion-actual-context-f8b4-source-preparation-v1.json','390c5323cf73d114fd8835f3fc7cc151acbef409a074b96992f1fae7fc614772')
    controls=obj(AUTHOR/'controls-before.json');require(controls==obj(AUTHOR/'controls-after.json'),'author controls changed')
    for path,value in controls.items():read(Path(path),value)
    plan=obj(CLOUD/'name-promotion-actual-context-f8b4-linux-dependencies-v1.json','51b8c3c1fcc2de11d5bffa876712aba4b9698b0b8850217b4807149086d75fe8')
    pins=obj(CLOUD/'name-promotion-actual-context-f8b4-linux-source-pins-v1.json','e761028ee5c5d231361dc09ae16fdb7a476618aaca5e3f88c5af1d784003cc52')
    base=obj(CLOUD/'name-promotion-arm-reads-f8b23-linux-dependencies-v1.json','84b9a84729c4c1188d0f8112d4ce250457cf20bff39ccf705b364023fbb0562f')
    sources={};resolved={}
    for name,row in plan['modules'].items():
        path=Path(row['path']);path=path if path.is_absolute()else ROOT/path
        if not path.is_relative_to(ROOT):
            require(str(path)in prep['generated_source_resolution'],'unapproved external provenance label')
            provenance=prep['generated_source_resolution'][str(path)]
            require(provenance['live_source_read']is False and provenance['expected_sha256']==row['sha256'],'source-only generated provenance')
            path=Path(provenance['retained_snapshot'])
        sources[name]=read(path,row['sha256']);resolved[str(path)]=row['sha256']
    validate_plan(plan,pins,base,sources,imports)
    require(obj(AUTHOR/'source-before.json')==obj(AUTHOR/'source-after.json')==resolved,'complete author source map')
    text=sources[NEW].decode();clean=mask(text);declarations=validate_statements(text)
    require(declarations==prep['sources'][NEW]['declarations'],'exact frozen declarations')
    require(len(text.splitlines())==233 and len(re.findall(r'\bProof\.',clean))==len(re.findall(r'\bQed\.',clean))==3,'three complete source scripts')
    require(len(re.findall(r'Print Assumptions\b',clean))==3,'three unexecuted assumption-print requests')
    require(not re.search(r'\b(?:Admitted|Axiom|Parameter|Conjecture|admit)\b',clean),'new assumption or admission')
    require(len(plan['targets'])==40 and sum(len(row['imports'])for row in plan['modules'].values())==8696,'exact edge/target counts')
    map_cases=[]
    for name,mutate in [
      ('change_inherited_B1',lambda p,pi:p['modules']['AguaLArenaNamePromotionInternerMemo'].__setitem__('sha256','0'*64)),
      ('change_inherited_B23',lambda p,pi:p['modules']['AguaLArenaNamePromotionActualReads']['imports'].pop()),
      ('restore_stale_persistent_ops',lambda p,pi:p['modules']['AguaLArenaTypedNamePersistentOps'].__setitem__('sha256','805e7aaf0b864bbbebafe7e19dac2c90dfbd36c84af9e524b2be1891e8f785a9')),
      ('omit_new_pin',lambda p,pi:pi.pop(NEW)),
      ('omit_new_import',lambda p,pi:p['modules'][NEW]['imports'].pop()),
      ('omit_new_target',lambda p,pi:p['targets'].pop()),
      ('duplicate_order',lambda p,pi:p['order'].__setitem__(-1,p['order'][0]))]:
        trial=copy.deepcopy(plan);trial_pins=copy.deepcopy(pins);mutate(trial,trial_pins)
        try:validate_plan(trial,trial_pins,base,sources,imports)
        except ValueError:map_cases.append({'name':name,'result':'rejected'})
        else:raise ValueError('bad map accepted: '+name)
    statement_cases=[]
    for name,old,new in [
      ('drop_initial_soundness','pn_context_sound:NamePromotionMemoSound st memo','pn_context_sound:True'),
      ('assume_final_context','PNContext hashes st rank memo(heap state) ->','PNContext hashes after rank memo(heap final) ->'),
      ('change_code_lookup','Some AguaCheckerSourceFn1282','Some AguaCheckerSourceFn1281'),
      ('weaken_return','values=[encode result]','True'),
      ('replace_actual_success','state=Ok(values,final) ->','state=Ok(values,state) ->'),
      ('lose_semantic_store','PNContext hashes after(nPersistentInternRank st rank view)memo(heap final)','PNContext hashes st rank memo(heap final)'),
      ('weaken_raw_flag','scratchFlag(heap final)=scratchFlag(heap state)','True'),
      ('change_numeric_query','memo(numberQuery parent num)state values final','memo NAnonymous state values final')]:
        require(old in text,'fixture source needle');trial=text.replace(old,new,1)
        try:validate_statements(trial)
        except ValueError:statement_cases.append({'name':name,'result':'rejected'})
        else:raise ValueError('bad statement accepted: '+name)
    for path,row in list(READS.items()):read(Path(path),row['sha256'])
    OUT.mkdir(exist_ok=False)
    report={'schema':'name_promotion_actual_context_f8b4_independent_source_checks_v1','checked_inputs':READS,'checked_file_count':len(READS),'inherited_B23_review_inputs':len(prior['checked_files']),'old_rows_preserved':874,'new_modules':[NEW],'module_count':875,'local_edges':8696,'targets':40,'whole_target_closure_and_topology_independently_reconstructed':True,'independent_parser_reused_from_pinned_prior_reviewer':True,'author_parser_or_freezer_executed':False,'context_fields':CONTEXT,'code_fields':CODE,'post_fields':POST,'exact_declarations':declarations,'lines':233,'proof_scripts':3,'map_refusals':map_cases,'statement_refusals':statement_cases,'positive_complete_map_and_statement_checks':2,'generated_source_resolution':prep['generated_source_resolution'],'actual_generated_paths_opened':False,'all_inputs_unchanged':True,'actual_compiler_kernel_coqdep_runtime_artifact_process_archive_lock':False,'proof_acceptance':False,'execution_authorization':False,'full_port_complete':False}
    raw=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
    with(OUT/'checks.json').open('xb')as stream:stream.write(raw)
    print(json.dumps({'checked_files':len(READS),'modules':875,'edges':8696,'targets':40,'map_refusals':len(map_cases),'statement_refusals':len(statement_cases),'checks_sha256':digest(raw)}))

if __name__=='__main__':main()
