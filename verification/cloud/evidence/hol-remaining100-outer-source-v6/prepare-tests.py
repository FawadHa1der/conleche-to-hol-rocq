import pathlib,re
C=pathlib.Path('/workspace/conleche-to-hol-rocq/verification/cloud');E=C/'evidence/hol-remaining100-outer-source-v6'
s=(C/'evidence/persistent-string-promotion-launcher-source-review-v5/test-gates-v1.py').read_text().split('# Entirely fictional FUTURE root-gate fixtures;')[0]
s=s.replace('import re\n','import re\nimport os, stat, sys, tempfile\n')
s=s.replace("E = C / 'evidence/persistent-string-promotion-launcher-source-review-v5'","E = C / 'evidence/hol-remaining100-outer-source-v6'\nPE = C / 'evidence/persistent-string-promotion-launcher-source-review-v5'")
s=s.replace("P = C / 'evidence/launch-persistent-string-promotion-actual-v5.py'","P = C / 'evidence/launch-hol-remaining100-actual-v6.py'").replace("PLAN = C / 'persistent-string-promotion-launcher-candidate-v5.json'","PLAN = C / 'remaining100-outer-launch-candidate-v6.json'")
s=s.replace("isinstance(n, ast.FunctionDef) and n.name not in", "isinstance(n, (ast.FunctionDef,ast.ClassDef)) and n.name not in")
s=s.replace("ns = dict(datetime=datetime,", "ns = dict(stat=stat,datetime=datetime,")
s=s.replace("BUILD=Path('/workspace/.proof-native/linux-persistent-string-promotion-v3')","BUILD=Path('/workspace/.proof-native/hol-linux-remaining100-v3'), EVIDENCE=Path('/workspace/.proof-native/hol-linux-remaining100-evidence-v3')")
s=re.sub(r"for field in \('recipe','root_recipe_review','independent_recipe_review'\):\n    descriptor=.*?\n",'',s)
s=s.replace("LOG=Path('/workspace/.proof-native/cloud-bootstrap/persistent-string-promotion-v3.log'),OUT=C/'evidence/persistent-string-promotion-actual-launch-v3'","LOG=Path('/workspace/.proof-native/cloud-bootstrap/hol-remaining100-v3.log'),OUT=C/'evidence/hol-remaining100-actual-launch-v6'")
s=s.replace("read(E/'fixture-paths.json')","read(PE/'fixture-paths.json')").replace("('hol18897','prefix28530','audit38403')","('hol18897','prefix28530','audit38403','execute53314')")
s=s.replace("good('all-collected-boundaries81'","good('all-collected-boundaries82'")
s=s.replace("good('exact-V3-recipe',lambda:ns['verify_recipe'](FakeSnapshot(),plan))\n",'')
start=s.index("for label, descriptor, keys, value in [")
end=s.index('\n',s.index("]: reject(label,'verify_recipe',plan,plan[descriptor]['path'],keys,value)",start))+1
s=s[:start]+s[end:]
s=s.replace("hasattr(exc,'scan_report') and 'observations' in exc.scan_report","hasattr(exc,'report') and 'observations' in exc.report")
guard='''\ndef forbid_actual(event,args):
    if event in ('subprocess.Popen','os.system','os.fork','fcntl.flock'):
        raise AssertionError('actual process/lock forbidden: '+event)
    if event=='open' and isinstance(args[0],(str,bytes)):
        value=os.fsdecode(args[0])
        if value.startswith(('/workspace/.proof-native','/workspace/.proof-linux','/proc/')):
            raise AssertionError('actual proof/native/proc access forbidden: '+value)
sys.addaudithook(forbid_actual)
'''
s=s.replace("C = Path('/workspace",guard+"\nC = Path('/workspace")
(E/'test-gates-v1.py').write_text(s)
