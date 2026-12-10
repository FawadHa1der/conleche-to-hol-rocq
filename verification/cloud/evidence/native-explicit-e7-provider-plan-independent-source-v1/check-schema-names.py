"""Inspect the schema's ASCII/path-escape pattern using finite supplied strings."""
from pathlib import Path
import hashlib,json,re
ROOT=Path('/workspace/conleche-to-hol-rocq');E=ROOT/'verification/cloud/evidence';HERE=E/'native-explicit-e7-provider-plan-independent-source-v1'
schema_path=E/'native-explicit-e7-provider-plan-source-v1/schema.json'
raw=schema_path.read_bytes();assert hashlib.sha256(raw).hexdigest()=='12a9a5edfccf76b87824694e8d089fd37f5dc4ae244bfa1e001cb1a939ede9fd'
frontier_path=E/'native-explicit-e7-source-design-v18/source-frontier.json';frontier_raw=frontier_path.read_bytes()
assert hashlib.sha256(frontier_raw).hexdigest()=='2b31ef124e68e70ea64cac14eee3a1901af5e82f79ee82504141bf3c37ebf1e5'
pattern=json.loads(raw)['$defs']['ModuleName']['items']['pattern'];compiled=re.compile(pattern)
frontier=json.loads(frontier_raw);components=sorted({p for name in frontier['nodes']for p in name.split('.')})
valid=['Pkg','u','0','0000','Unicode_λ','a b']
invalid=['','a.b','a/b','a\\b','a\x00b','.','..']
bad_frozen=[x for x in components if compiled.fullmatch(x)is None]
bad_valid=[x for x in valid if compiled.fullmatch(x)is None]
bad_invalid=[x for x in invalid if compiled.fullmatch(x)is not None]
result={'schema':'e7_independent_schema_name_pattern_v1','schema_sha256':hashlib.sha256(raw).hexdigest(),
        'pattern':pattern,'frozen_components':len(components),'valid_fixtures':valid,'invalid_fixtures':invalid,
        'rejected_frozen_components':bad_frozen,'rejected_valid':bad_valid,'accepted_invalid':bad_invalid,
        'python_re_subset_check_not_full_JSONSchema_validation':True,'actual_provider_access':False,'proof_acceptance':False,'full_port_complete':False}
with(HERE/'schema-name-pattern-results-v1.json').open('x')as f:json.dump(result,f,sort_keys=True,indent=2,ensure_ascii=True);f.write('\n')
print(json.dumps({'frozen_components':len(components),'rejected_frozen_components':len(bad_frozen),'rejected_valid':bad_valid,'accepted_invalid':bad_invalid}))
assert not bad_frozen and not bad_valid and not bad_invalid
