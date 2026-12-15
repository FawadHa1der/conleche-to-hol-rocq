from pathlib import Path
import hashlib,json,re,sys
base=Path(sys.argv[1])
next_plan=Path('plan.json')
prev_plan=Path('../agua-pending-verdict-v7/plan.json')
old=json.loads(prev_plan.read_text())['modules']
new=json.loads(next_plan.read_text())['modules']
assert old.keys()==new.keys()
roots=0
for m in sorted(old):
    a,b=old[m],new[m]
    assert a['imports']==b['imports']
    if a==b or m=='AguaLPendingPromoted':
        continue
    original=(base/(m+'.v')).read_bytes()
    current=(Path('../../../..')/b['path']).read_bytes()
    assert hashlib.sha256(original).hexdigest()==a['sha256']
    assert hashlib.sha256(current).hexdigest()==b['sha256']
    if m=='AguaLPendingFailure':
        original=original.replace(b'rewrite one_low in Run. discriminate.',b'rewrite one_low in Run. discriminate Run.')
    before=re.findall(rb'^Print Assumptions ([a-zA-Z0-9_.]+)\.$',original,re.M)
    assert len(before)>1
    assert original.replace(b''.join(b'Print Assumptions '+n+b'.\n' for n in before),
                            b'Print Assumptions\n  '+b'\n  '.join(before)+b'.\n')==current
    roots+=len(before)
    print(m,len(before),'roots retained in order')
assert roots==18
print(roots,'roots total, no kernel or proof credit')
