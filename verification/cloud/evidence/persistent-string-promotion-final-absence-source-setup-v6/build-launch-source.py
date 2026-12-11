"""Render late-bound absence launch source; never activate or scan anything."""
import argparse,ast,hashlib,json,re
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
HERE=E/'persistent-string-promotion-final-absence-source-setup-v6'
OLD=E/'persistent-string-promotion-final-absence-root-launch-v5';OUT=E/'persistent-string-promotion-final-absence-root-launch-v6'
BASELINES={'issue-request.py':'9466d58cf9403f172bfb27c54198f8c0f78061b7b70828f09e2ab7c3abf0a078','confirm-scan.py':'077ab6c6e8f9d4268415115a9470e184bbc1ec086832c8e3506a0d0a45119a64'}
PARAMETERS={'root_source_review_sha256','actual_capture_acceptance_sha256','prepared_result_sha256'}
def digest(raw):return hashlib.sha256(raw).hexdigest()
def encode(value):return (json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def validate_parameters(value):
    assert type(value)is dict and set(value)==PARAMETERS,'exact three late-bound pins'
    assert all(type(v)is str and re.fullmatch('[0-9a-f]{64}',v)for v in value.values()),'all three actual pins required; null is inert'
    return value
def substitutions(name,parameters):
    validate_parameters(parameters)
    common={
      'persistent-string-promotion-final-absence-source-v4':'persistent-string-promotion-final-absence-source-v5',
      'persistent-string-promotion-final-absence-root-launch-v5':'persistent-string-promotion-final-absence-root-launch-v6',
      'persistent-string-promotion-final-absence-v5':'persistent-string-promotion-final-absence-v6',
      'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v5.json':'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json',
      '735fec1aaa29ec4b9671650577a9151a67652931c3706b7f127239c1966fd8bb':'f7fcaff45f34b2ca5c5e5a6e1800ed0d3002afaf4e82824c971177c297ca285e',
      '3361ae194c096e688605d21829079f1056d663134830f6be52885636fb7b9cb1':parameters['actual_capture_acceptance_sha256'],
      'c7bbfc09fd9b42119ba50161554c7cafafac150a2997e9f8f58f4064170e33b6':parameters['prepared_result_sha256']}
    if name=='issue-request.py':common.update({
      'persistent-string-promotion-boundary-bindings-v5':'persistent-string-promotion-boundary-bindings-v6',
      'persistent-string-promotion-final-absence-root-disposition-v5.json':'persistent-string-promotion-final-absence-root-disposition-v6.json',
      'persistent-string-promotion-final-absence-root-source-review-v4.json':'persistent-string-promotion-final-absence-root-source-review-v5.json',
      'c0b1c98bf57ef54db510aebe8a9ce8c2df2be63ed797a9c65ef92883cb8e88f8':'a8fc8fb175832e55ee1f2254ab0bf192c121d083156790e1297c5dde2928df3c',
      'a2cf62fd5dadaf73c48ac9b6a4c4cb46ad64558281b1760bfec17669304ae221':parameters['root_source_review_sha256'],
      '[35992,46479,72360,87689]':'[35992,46479,64642,72360,73700,87689]'})
    else:
      assert name=='confirm-scan.py'
      common.update({'cecf77a5c19514a657fbd269d818f19d56fd7393510bebd78595c3dc68541b20':'ac781ea80976f633c626eb8e9371ef618e73bf634cb5a9cc926ad2221f6f8ae4','persistent-string-promotion-final-absence-root-actual-terminal-review-v2.json':'persistent-string-promotion-final-absence-root-actual-terminal-review-v3.json'})
    return common
def render(name,raw,parameters):
    assert name in BASELINES and digest(raw)==BASELINES[name],'pinned predecessor source'
    changes=substitutions(name,parameters);text=raw.decode();counts={}
    for old,new in changes.items():
        assert old!=new and new not in text,'fresh distinct source values required'
        count=text.count(old);assert count>0,(name,old)
        counts[old]=count;text=text.replace(old,new)
    reverse=text
    for old,new in reversed(list(changes.items())):
        assert reverse.count(new)==counts[old]
        reverse=reverse.replace(new,old)
    assert reverse.encode()==raw,'exact inverse conservation'
    before={n.name:ast.get_source_segment(raw.decode(),n)for n in ast.parse(raw).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
    after={n.name:ast.get_source_segment(text,n)for n in ast.parse(text).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
    assert before==after,'every helper definition byte identical'
    return text.encode(),{'substitution_occurrences':counts,'unchanged_definitions':sorted(before),'inverse_substitution_byte_identical':True}
def save(path,raw):
    with path.open('xb')as f:f.write(raw)
    return {'path':str(path),'sha256':digest(raw)}
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--parameters',required=True);args=parser.parse_args()
    raw=Path(args.parameters).read_bytes();parameters=validate_parameters(json.loads(raw))
    outputs={};conservation={}
    for name in BASELINES:outputs[name],conservation[name]=render(name,(OLD/name).read_bytes(),parameters)
    OUT.mkdir(exist_ok=False)
    refs={name:save(OUT/name,value)for name,value in outputs.items()}
    result={'schema':'persistent_string_promotion_final_absence_launch_source_generation_v6','parameters':{'path':str(Path(args.parameters).resolve()),'sha256':digest(raw)},'sources':refs,'conservation':conservation,'actual_request_issued':False,'actual_scan_performed':False,'source_review_clearance_claimed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
    save(OUT/'source-generation.json',encode(result));print(json.dumps(result,sort_keys=True))
if __name__=='__main__':main()
