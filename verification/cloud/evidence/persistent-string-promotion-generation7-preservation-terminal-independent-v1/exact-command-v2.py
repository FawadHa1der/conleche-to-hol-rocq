"""Add exact observed all-token POSIX quoting; preserve original raw returns and review."""
import datetime,hashlib,json,shlex
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-generation7-preservation-terminal-independent-v1'
def read(p,d):
 b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==d;return b
old=H/'review.json';record=json.loads(read(old,'ca540d172a07139d4c1bbbc9710c790941a3def8925c0a019e64acd8bff3fadc'))
cp=E/'persistent-string-promotion-generation7-preservation-actual-v1/tool-terminal-collection.json'
raw=read(cp,'9f70f030d380889cf8619ab8b7e0da7d75363db92cba6378cbb200e528eca034');collection=json.loads(raw)
tp=E/'persistent-string-promotion-generation7-preservation-root-source-v1/command-template.json'
template=json.loads(read(tp,'85c69ab92a684198eb4508bad9fae1d8c700ccd21b60568b7f4373f1f676abb9'))
argv=list(template['argv']);assert argv[-1]is None;argv[-1]='29d1eac89f426781d0d6c8f393865c339e80664394f4814a61cb0d1f722ca9ac'
expected=' '.join("'" + token.replace("'", "'\\''") + "'" for token in argv)
actual=collection['start']['arguments']['cmd']
assert actual==expected,'exact every-token POSIX single quoting required'
assert shlex.split(actual)==argv,'independently pinned full argv unchanged'
assert collection['session_id']==87576 and collection['start']['tool_result']['chunk_id']=='c4b467'
assert cp.read_bytes()==raw,'raw collection unchanged'
assert json.loads((H/'review-tool-return.json').read_bytes())['tool_result']['exit_code']==0
record['recorded_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat()
record['prior_metadata_review']={'path':str(old),'sha256':'ca540d172a07139d4c1bbbc9710c790941a3def8925c0a019e64acd8bff3fadc'}
record['checked_files'][str(old)]=record['prior_metadata_review']['sha256']
for p in [Path(__file__),H/'review-tool-return.json']:
 record['checked_files'][str(p)]=hashlib.sha256(p.read_bytes()).hexdigest()
record['checks']+=['exact observed every-token POSIX single-quoted command bytes','same independently reviewed argv after shlex.split','closed session87576/startc4b467 encoder check only; raw collection untouched']
record['check_count']=len(record['checks'])
record['dispatch_encoding']='Exact single quotes around EVERY argv token; inner single quotes replaced by POSIX quote-close/backslash-quote/reopen sequence. Also exact shlex.split argv equality. No collection normalization.'
record['raw_tool_collection_unchanged']=True
record['inherited_validator_executed_or_modified']=False
record['source_of_additive_constraint']='Root requested exact observed quoting after its separate114465 confirmation rejected minimal shlex.join encoding. This reviewer did not execute that root confirmer; its rejection is not replicated or discarded here.'
record['checked_files']=dict(sorted(record['checked_files'].items()))
out=H/'review-v2.json';b=(json.dumps(record,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
with out.open('xb')as f:f.write(b)
print(json.dumps({'review':{'path':str(out),'sha256':hashlib.sha256(b).hexdigest()},'checks':record['check_count'],'checked_files':len(record['checked_files']),'terminal_receipt_resource_review_passed':True,'full_port_complete':False},sort_keys=True))

