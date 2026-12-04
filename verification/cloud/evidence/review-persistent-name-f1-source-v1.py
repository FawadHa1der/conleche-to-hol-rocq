#!/usr/bin/env python3
"""Independent F1 source review evidence; no proof tools or artifact reads."""
import hashlib
import json
import os
from pathlib import Path
import re
import sys

sys.dont_write_bytecode=True
ROOT=Path('/workspace/conleche-to-hol-rocq')
CLOUD=ROOT/'verification/cloud'
GENERATED=Path('/workspace/.proof-native/linux-generated')
UPSTREAM=Path('/workspace/upstream-con-agua')
DEST=CLOUD/'evidence/persistent-name-f1-independent-source-v1'
NAMES=['AguaLArenaTypedNamePersistentDenotation','AguaLArenaTypedNamePersistentOverlays']

def guard(event,args):
    if event in ('subprocess.Popen','os.system','os.fork','os.posix_spawn','os.exec'):
        raise AssertionError('proof/process execution forbidden')
    if event in ('os.scandir','os.listdir')and args and isinstance(args[0],(str,bytes,os.PathLike)):
        if '/workspace/.proof-native' in os.fsdecode(args[0]):
            raise AssertionError('native/prefix directory scan forbidden')
    if event=='open'and args and isinstance(args[0],(str,bytes,os.PathLike)):
        path=Path(os.fsdecode(args[0]))
        if '/workspace/.proof-native' in str(path):
            assert path.is_relative_to(GENERATED) and path.suffix=='.v','non-source native read forbidden'
sys.addaudithook(guard)

def allowed(path):
    return path.is_relative_to(ROOT) or (path.is_relative_to(UPSTREAM)and path.suffix=='.lean') or (
        path.is_relative_to(GENERATED)and path.suffix=='.v')
def sha(path):
    path=Path(path);assert allowed(path),path
    return hashlib.sha256(path.read_bytes()).hexdigest()
def load(path):return json.loads(Path(path).read_bytes())
def write(path,value):
    with path.open('x')as stream:json.dump(value,stream,indent=2,sort_keys=True);stream.write('\n')

# Independent lexical pass: preserve character positions outside comments and
# strings. Only the source's explicit local Require directives count as edges.
def code_only(text):
    out=list(text);i=0;depth=0;string=False
    while i<len(text):
        pair=text[i:i+2]
        if depth:
            if pair=='(*':out[i:i+2]='  ';depth+=1;i+=2
            elif pair=='*)':out[i:i+2]='  ';depth-=1;i+=2
            else:out[i]='\n'if text[i]=='\n'else' ';i+=1
        elif string:
            if pair=='""':out[i:i+2]='  ';i+=2
            else:
                if text[i]=='"':string=False
                out[i]='\n'if text[i]=='\n'else' ';i+=1
        elif pair=='(*':out[i:i+2]='  ';depth=1;i+=2
        elif text[i]=='"':out[i]=' ';string=True;i+=1
        else:i+=1
    assert not depth and not string,'unclosed source comment/string'
    return ''.join(out)

def imports(text):
    lexical=code_only(text)
    requires=re.findall(r'\bFrom\s+ConLeche\s+Require\s+(?:Import|Export)\s+((?:[A-Za-z_][A-Za-z0-9_]*\s*)+)\.(?=\s|$)',lexical)
    found=sorted(set(word for block in requires for word in block.split()))
    all_local=re.findall(r'\bFrom\s+ConLeche\s+Require\b',lexical)
    assert len(all_local)==len(requires),'unsupported local Require directive'
    return found

assert not DEST.exists()
assert sha(CLOUD/'evidence/persistent-name-f1-source-v1/manifest.json')=='a3e8a8d98205025833fe1361dd0a5b62119d58d5caca346c2d5e9a2c7b8a4f1f'
assert sha(CLOUD/'persistent-name-f1-source-preparation-v1.json')=='5d3857213f91459a6791dbb3a309f9074408646d2e6e520d8a95e606c18509f2'
assert sha(CLOUD/'persistent-name-f1-linux-dependencies-v1.json')=='d45ce0ac0ee74967eb5aeed2ce151e1f6c19b567b2b99ccb9df246210470be7e'
manifest=load(CLOUD/'evidence/persistent-name-f1-source-v1/manifest.json')
old=load(CLOUD/'persistent-string-promotion-linux-dependencies-v1.json')
new=load(CLOUD/'persistent-name-f1-linux-dependencies-v1.json')
oldpins=load(CLOUD/'persistent-string-promotion-linux-source-pins-v1.json')
newpins=load(CLOUD/'persistent-name-f1-linux-source-pins-v1.json')
controls=load(CLOUD/'evidence/persistent-name-f1-source-v1/bound-controls-before.json')
assert controls==load(CLOUD/'evidence/persistent-name-f1-source-v1/bound-controls-after.json')
original_source=load(CLOUD/'evidence/persistent-name-f1-source-v1/closure-source-before.json')
assert original_source==load(CLOUD/'evidence/persistent-name-f1-source-v1/closure-source-after.json')
before={}
for path,digest in controls.items():assert sha(path)==digest,path;before[path]=digest
for relative,digest in manifest['files'].items():
    path=ROOT/relative;assert sha(path)==digest,relative;before[str(path)]=digest
before[str(CLOUD/'evidence/persistent-name-f1-source-v1/manifest.json')]=sha(CLOUD/'evidence/persistent-name-f1-source-v1/manifest.json')
assert len(old['modules'])==old['module_count']==len(old['order'])==694
assert len(new['modules'])==new['module_count']==len(new['order'])==696
assert new['targets']==old['targets']+NAMES
assert new['order']==old['order']+NAMES
assert set(new['modules'])-set(old['modules'])==set(NAMES)
assert all(new['modules'][name]==row for name,row in old['modules'].items())
assert oldpins=={name:row['sha256']for name,row in old['modules'].items()}
assert newpins=={name:row['sha256']for name,row in new['modules'].items()}
closure={};edges=0;seen=set();parsed={}
for name in new['order']:
    row=new['modules'][name];path=(ROOT/row['path']).resolve(strict=True)
    assert path.suffix=='.v' and allowed(path)
    actual=sha(path);assert actual==row['sha256']==original_source[str(path)],name
    body=path.read_text();parsed[name]=imports(body)
    assert parsed[name]==row['imports'],name
    assert set(parsed[name])<=seen,name
    seen.add(name);edges+=len(parsed[name]);closure[str(path)]=actual;before[str(path)]=actual
assert edges==6692
visited=set();order=[]
def visit(name):
    if name in visited:return
    visited.add(name)
    for child in parsed[name]:visit(child)
    order.append(name)
for name in new['targets']:visit(name)
assert order==new['order'] and visited==set(new['modules'])

statements=load(CLOUD/'evidence/persistent-name-f1-source-v1/declaration-statements.json')
checks=[]
for name,expected in zip(NAMES,[5,6]):
    path=ROOT/'rocq'/(name+'.v');body=path.read_text();lexical=code_only(body)
    assert path.read_bytes()==(CLOUD/'evidence/persistent-name-f1-source-v1/sources'/(name+'.v')).read_bytes()
    assert not re.search(r'\b(?:Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Abort|admit|admitted|exact_no_check|vm_cast_no_check|native_cast_no_check)\b',lexical)
    assert len(re.findall(r'\bProof\.',lexical))==len(re.findall(r'\bQed\.',lexical))==expected
    exported=re.findall(r'(?m)^(?:Theorem|Lemma)\s+(\w+)\b',lexical)
    assert len(exported)==expected
    assert re.findall(r'(?m)^Print Assumptions ([\w.]+)\.',lexical)==[name+'.'+item for item in exported]
    for theorem in exported:
        row=statements[name]['statements'][theorem]
        assert row['text']in body and hashlib.sha256(row['text'].encode()).hexdigest()==row['sha256']
    assert len(body.splitlines())==statements[name]['line_count']
    checks.append({'path':str(path),'sha256':sha(path),'lines':len(body.splitlines()),'proofs':expected,
                   'direct_imports':parsed[name],'exports':exported,'full_print_assumptions_coverage':True,
                   'forbidden_source_token_scan_clear':True,'frozen_statement_hashes_match':True})

anchor_ranges={
 'AguaLArenaTypedNamePersistentOps.v':[(20,40),(54,61),(109,114),(123,124)],
 'AguaLArenaTypedNameRank.v':[(29,54),(74,82)],
 'AguaLArenaTypedNameDenotation.v':[(41,53)],
 'AguaLArenaTypedNameProjection.v':[(46,61)],
 'AguaLArenaTypedNameInternTables.v':[(45,53),(79,86)],
 'AguaLArenaTypedNameStringBytes.v':[(91,120)],
 'AguaLArenaTypedNamePromotionWF.v':[(23,42),(84,94)],
}
anchors=[]
for filename,ranges in anchor_ranges.items():
    path=ROOT/'rocq'/filename;lines=path.read_text().splitlines(keepends=True)
    anchors.append({'path':str(path),'sha256':sha(path),'excerpts':[
        {'start_line':first,'end_line':last,'text':''.join(lines[first-1:last]),
         'sha256':hashlib.sha256(''.join(lines[first-1:last]).encode()).hexdigest()}for first,last in ranges]})

DEST.mkdir()
write(DEST/'inputs-before.json',before)
write(DEST/'source-checks.json',{'schema':'persistent_name_f1_independent_source_checks_v1',
 'candidate_manifest_sha256':sha(CLOUD/'evidence/persistent-name-f1-source-v1/manifest.json'),
 'bound_control_inventory_count':len(controls),'all_bound_controls_match':True,
 'prior694_module_rows_order_targets_and_source_hashes_unchanged':True,
 'new696_plan_source_hashes_and_independently_parsed_imports_match':True,
 'targets_old_prefix_plus_exact_two_new':True,'order_old_prefix_plus_exact_two_new':True,
 'source_modules':696,'local_import_edges':6692,'added_local_import_edges':17,
 'new_source_lines':sum(row['lines']for row in checks),'new_proof_scripts':sum(row['proofs']for row in checks),
 'new_module_checks':checks,'semantic_dependency_anchors':anchors,
 'actual_coqdep_compiler_kernel_check_performed':False,'proof_acceptance':False,'full_port_complete':False})
after={path:sha(path)for path in before}
assert after==before
write(DEST/'inputs-after.json',after)
print(json.dumps({'checked_input_paths':len(before),'bound_controls':len(controls),'source_modules':696,
 'local_import_edges':6692,'proof_scripts':11,'existing_source_or_queue_edits':False,'proof_acceptance':False}))
