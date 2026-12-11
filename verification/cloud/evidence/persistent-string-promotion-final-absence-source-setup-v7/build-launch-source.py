"""Render next absence launch source only after three real pins are supplied."""
import argparse,ast,hashlib,json,re
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
HERE=E/'persistent-string-promotion-final-absence-source-setup-v7'
OLD=E/'persistent-string-promotion-final-absence-root-launch-v6';OUT=E/'persistent-string-promotion-final-absence-root-launch-v7'
BASELINES={'issue-request.py':'7584a4970f26c79b4d705e36d9faf57a238c964a2ee58dbffb532550619fa0ca','confirm-scan.py':'9d428b6fbdb9425e96539b7cba1ec6480a2922a391964e79715627589383bb08'}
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
      'persistent-string-promotion-final-absence-source-v5':'persistent-string-promotion-final-absence-source-v6',
      'persistent-string-promotion-final-absence-root-launch-v6':'persistent-string-promotion-final-absence-root-launch-v7',
      'persistent-string-promotion-final-absence-v6':'persistent-string-promotion-final-absence-v7',
      'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json':'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v7.json',
      'f7fcaff45f34b2ca5c5e5a6e1800ed0d3002afaf4e82824c971177c297ca285e':'e5c7ba843329f498362bd815e9686ddd4cdb8816b469b84c5f5644c75d88182c',
      'b0855bf10f00e5787264921cbf4f040e18da320ae973ebc09008d8621c3b449a':parameters['actual_capture_acceptance_sha256'],
      '2ddfd6407c5295ea7f1a729f906b8ca6d0e6dc5d4b54f374ac92f8ae480c412d':parameters['prepared_result_sha256']}
    if name=='issue-request.py':common.update({
      'persistent-string-promotion-boundary-bindings-v6':'persistent-string-promotion-boundary-bindings-v7',
      'persistent-string-promotion-final-absence-root-disposition-v6.json':'persistent-string-promotion-final-absence-root-disposition-v7.json',
      'persistent-string-promotion-final-absence-root-source-review-v5.json':'persistent-string-promotion-final-absence-root-source-review-v6.json',
      'a8fc8fb175832e55ee1f2254ab0bf192c121d083156790e1297c5dde2928df3c':'f031a455a6529ae575aa48f7eda9674c46a873c7e68c198544e8df2d5573e873',
      'f290e12958238a7338126ba2ed887b47edc79e0861d41fa8268ec7db4e098206':parameters['root_source_review_sha256'],
      '[35992,46479,64642,72360,73700,87689]':'[20696,35992,42707,46293,46479,64642,70628,72360,73700,87689]'})
    else:
      assert name=='confirm-scan.py'
      common.update({'ac781ea80976f633c626eb8e9371ef618e73bf634cb5a9cc926ad2221f6f8ae4':'39ac29853c0eb91635a20469e5d3fb5fa03f35917bd2eb037ab5ae770c5a8266','persistent-string-promotion-final-absence-root-actual-terminal-review-v3.json':'persistent-string-promotion-final-absence-root-actual-terminal-review-v4.json'})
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
    result={'schema':'persistent_string_promotion_final_absence_launch_source_generation_v7','parameters':{'path':str(Path(args.parameters).resolve()),'sha256':digest(raw)},'sources':refs,'conservation':conservation,'actual_request_issued':False,'actual_scan_performed':False,'source_review_clearance_claimed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
    save(OUT/'source-generation.json',encode(result));print(json.dumps(result,sort_keys=True))
if __name__=='__main__':main()
