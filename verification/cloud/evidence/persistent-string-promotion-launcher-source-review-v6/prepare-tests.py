from pathlib import Path
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud');E=C/'evidence/persistent-string-promotion-launcher-source-review-v6';old=(C/'evidence/persistent-string-promotion-launcher-source-review-v5/test-gates-v1.py').read_text();s=old[:old.index('# Entirely fictional FUTURE root-gate fixtures')]
s=s.replace("E = C / 'evidence/persistent-string-promotion-launcher-source-review-v5'","E = C / 'evidence/persistent-string-promotion-launcher-source-review-v6'\nE5 = C / 'evidence/persistent-string-promotion-launcher-source-review-v5'")
s=s.replace('launch-persistent-string-promotion-actual-v5.py','launch-persistent-string-promotion-actual-v6.py').replace('persistent-string-promotion-launcher-candidate-v5.json','persistent-string-promotion-launcher-candidate-v6.json')
s=s.replace("linux-persistent-string-promotion-v3'","linux-persistent-string-promotion-v4'").replace("persistent-string-promotion-v3.log'","persistent-string-promotion-v4.log'").replace("persistent-string-promotion-actual-launch-v3'","persistent-string-promotion-actual-launch-v4'")
s=s.replace("fixture_paths_v2=read(E/'fixture-paths.json')","fixture_paths_v2=read(E5/'fixture-paths.json')")
s=s.replace("for name in ('hol18897','prefix28530','audit38403'):","for name in ('hol18897','prefix28530','audit38403','preservation2664'):")
s=s.replace("cases=[]\ndef good", "for d in (plan['concrete_recipe'],read(Path(plan['concrete_recipe']['path']))['expected_request']):\n    assert sha(Path(d['path']))==d['sha256'];records[d['path']]=read(Path(d['path']))\nimport stat\nns['stat']=stat\ncases=[]\ndef good")
s=s.replace('all-collected-boundaries81','all-collected-boundaries124').replace('exact-V3-recipe','exact-V4-recipe')
(E/'test-gates-v1.py').write_text(s)
