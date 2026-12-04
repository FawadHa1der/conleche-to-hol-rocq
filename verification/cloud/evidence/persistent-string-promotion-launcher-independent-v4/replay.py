"""Replay exact frozen pure harness, redirecting only its exclusive output file."""
import hashlib,json,pathlib,runpy
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence/persistent-string-promotion-launcher-independent-v4';A=C/'evidence/persistent-string-promotion-launcher-source-review-v4'
original_open=pathlib.Path.open;original_bytes=pathlib.Path.read_bytes;original_text=pathlib.Path.read_text
checked={};writes=[]
def guard(path):
 p=pathlib.Path(path);assert p.is_absolute() and p.is_relative_to(R),('repository-only read',str(p));return p
def read_bytes(self):
 p=guard(self);b=original_bytes(p);d=hashlib.sha256(b).hexdigest();assert str(p) not in checked or checked[str(p)]==d;checked[str(p)]=d;return b
def read_text(self,*args,**kwargs):
 # All harness source/evidence text is UTF-8; record exact bytes independently.
 read_bytes(self);return original_text(self,*args,**kwargs)
def guarded_open(self,mode='r',*args,**kwargs):
 p=guard(self)
 if any(t in mode for t in 'wax+'):
  assert p==A/'pure-tests-v1.json' and mode=='x',('unexpected write',str(p),mode)
  writes.append({'original':str(p),'redirected':str(E/'replayed-tests.json'),'mode':mode});return original_open(E/'replayed-tests.json',mode,*args,**kwargs)
 return original_open(p,mode,*args,**kwargs)
pathlib.Path.read_bytes=read_bytes;pathlib.Path.read_text=read_text;pathlib.Path.open=guarded_open
h=A/'test-gates-v1.py';assert hashlib.sha256(read_bytes(h)).hexdigest()=='9547efdce524c7e9440d6b8d94bc70ade1809a343587380b4a57a07a7a34db6a'
namespace={'__file__':str(h),'__name__':'independent_pure_replay'}
exec(compile(read_text(h),str(h),'exec'),namespace)
pathlib.Path.read_bytes=original_bytes;pathlib.Path.read_text=original_text;pathlib.Path.open=original_open
assert len(writes)==1
for p,d in checked.items():assert hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()==d
replayed=json.loads((E/'replayed-tests.json').read_text());frozen=json.loads((A/'pure-tests-v1.json').read_text());assert replayed==frozen
(E/'replay-inputs.json').write_text(json.dumps(checked,indent=2,sort_keys=True)+'\n')
(E/'replay-result.json').write_text(json.dumps({'schema':'persistent_string_promotion_v4_independent_pure_replay_v1','exact_harness_sha256':'9547efdce524c7e9440d6b8d94bc70ade1809a343587380b4a57a07a7a34db6a','only_output_redirect':writes,'checked_repository_files':len(checked),'checked_before_after_equal':True,'result_exactly_equals_frozen_author_result':True,'positive_count':7,'negative_count':154,'actual_launcher_import_or_execution':False,'actual_preflight':False,'real_proc_build_prefix_object_access':False,'proof_tools_or_lock':False,'proof_acceptance':False,'full_port_complete':False},indent=2,sort_keys=True)+'\n')
print(json.dumps({'independent_replay_passed':True,'repository_files':len(checked),'positive':7,'negative':154}))
