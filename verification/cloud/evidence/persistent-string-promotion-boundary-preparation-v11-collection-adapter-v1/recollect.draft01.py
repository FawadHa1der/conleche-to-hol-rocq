"""Root-only fresh recording of preserved actual returns; no new tool execution."""
import argparse,copy,datetime,hashlib,json,math,os,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';HERE=E/'persistent-string-promotion-boundary-preparation-v11-collection-adapter-v1';DEST=HERE/'retained-v1';L=E/'persistent-string-promotion-boundary-preparation-root-launch-v11';A=E/'persistent-string-promotion-boundary-preparation-v11'
FIXED={
 'collection':{'path':str(L/'tool-terminal-collection.json'),'sha256':'e05b86759fcae1af74df7359c6bd989a1f60b4566b03d2ef585da1da69e05445','bytes':15676},
 'poll1':{'path':str(L/'poll-001.json'),'sha256':'db3cfbf4041c0dd01d3720e7d845ac41380f900a511d97ce9656ef75a7ca2a72','bytes':356},
 'poll2':{'path':str(L/'poll-002.json'),'sha256':'f04fae5109aed41534d2d308c1370ce2cdda2b48fa0e9978e96d535b036e3a0d','bytes':5814},
 'start':{'path':str(L/'start.json'),'sha256':'0febccd85518197c1ef2fb9296a59f6f542134f1d70dd572311c63ee5d8cec8c','bytes':3265},
 'outcome':{'path':str(A/'outcome.json'),'sha256':'d4fb63171b388be126092f73e59b0eb6adf84ce8a370e2623c415b447dddad39','bytes':5275}}
FLAGS={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False,'actual_full_preparation_accepted':False}
def need(value,message):
 if not value:raise ValueError(message)
def sha(raw):return hashlib.sha256(raw).hexdigest()
def encode(value):return(json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def strict(raw):
 def pairs(items):
  result={}
  for k,v in items:need(k not in result,'duplicate JSON key');result[k]=v
  return result
 def fail(value):raise ValueError('nonfinite JSON')
 def floating(value):
  result=float(value);need(math.isfinite(result),'nonfinite number');return result
 return json.loads(raw.decode(),object_pairs_hook=pairs,parse_constant=fail,parse_float=floating)
def utc(text):
 need(type(text)is str,'UTC text');value=datetime.datetime.fromisoformat(text);need(value.utcoffset()==datetime.timedelta(0),'UTC offset');return value
def clock_text(text):
 need(type(text)is str,'original clock text');value=datetime.datetime.strptime(text,'%Y-%m-%d %H:%M:%S UTC');need(value.strftime('%Y-%m-%d %H:%M:%S UTC')==text,'exact whole-second clock form');return value.replace(tzinfo=datetime.timezone.utc)
def identity(value):return tuple(getattr(value,'st_'+k)for k in ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns'))
def read_fixed(path,digest,expected_bytes=None,limit=16*2**20):
 need(type(path)is str and type(digest)is str and len(digest)==64 and all(x in '0123456789abcdef'for x in digest),'fixed descriptor')
 p=Path(path);need(p.is_relative_to(C)and str(p)==path and '\\'not in path and all(x not in ('.','..','.env')and not x.endswith('.env')for x in p.parts),'canonical metadata path')
 need(type(limit)is int and 0<=limit<=16*2**20,'fixed reader cap')
 if expected_bytes is not None:need(type(expected_bytes)is int and 0<=expected_bytes<=limit,'exact known length')
 parents={}
 for q in reversed(p.parents):
  s=q.lstat();need(stat.S_ISDIR(s.st_mode)and not stat.S_ISLNK(s.st_mode)and q.resolve(strict=True)==q,'real canonical metadata ancestor');parents[str(q)]=(s.st_mode,s.st_dev,s.st_ino,s.st_nlink)
 before=p.lstat();need(stat.S_ISREG(before.st_mode)and before.st_nlink==1 and p.resolve(strict=True)==p and before.st_size<=limit,'bounded regular single-link metadata')
 if expected_bytes is not None:need(before.st_size==expected_bytes,'before exact metadata length')
 with p.open('rb')as stream:
  need(identity(os.fstat(stream.fileno()))==identity(before),'opened metadata identity');raw=stream.read(limit+1);need(identity(os.fstat(stream.fileno()))==identity(before),'metadata stable while open')
 need(identity(p.lstat())==identity(before)and p.resolve(strict=True)==p,'metadata path stable')
 for name,expected in parents.items():
  q=Path(name);s=q.lstat();need((s.st_mode,s.st_dev,s.st_ino,s.st_nlink)==expected and q.resolve(strict=True)==q,'metadata ancestor stable')
 need(len(raw)<=limit and len(raw)==before.st_size and(expected_bytes is None or len(raw)==expected_bytes)and sha(raw)==digest,'exact metadata bytes/hash');return raw
def preserved_documents(metadata):
 need(type(metadata)is dict and set(metadata)=={r['path']for r in FIXED.values()},'exact five immutable original inputs')
 docs={}
 for role,ref in FIXED.items():
  raw=metadata[ref['path']];need(type(raw)is bytes and len(raw)==ref['bytes']and sha(raw)==ref['sha256'],'pinned original metadata');docs[role]=strict(raw)
 old=docs['collection'];polls=[docs['poll1'],docs['poll2']]
 need(set(old)==set('schema recorded_utc session_id tool arguments tool_result start collections direct_tool_terminal_collected proof_acceptance full_port_complete'.split()),'original full11 collection')
 need(old['schema']=='persistent_string_promotion_boundary_preparation_actual_tool_terminal_collection_v1'and old['session_id']==85836 and type(old['session_id'])is int and old['start']==docs['start']and old['collections']==polls,'exact preserved start/two polls/session')
 need(old['direct_tool_terminal_collected']is True and old['proof_acceptance']is False and old['full_port_complete']is False,'original actual collection no acceptance')
 need(old['start']['tool_result']['chunk_id']=='6441dd'and[p['tool_result']['chunk_id']for p in polls]==['29201f','f02e9f'],'actual retained chunks')
 for poll in polls:need(set(poll)=={'tool','arguments','tool_result','recorded_utc'},'original closed poll')
 for key in ['tool','arguments','tool_result']:need(old[key]==polls[-1][key],'original terminal joins')
 times=[clock_text(p['recorded_utc'])for p in polls];need(times[0]<=times[1]<=clock_text(old['recorded_utc']),'original whole-second wrapper ordering')
 return docs
def replace_recorded_utc(original,stamp):
 utc(stamp);result=copy.deepcopy(original);result['recorded_utc']=stamp
 need({k:v for k,v in result.items()if k!='recorded_utc'}=={k:v for k,v in original.items()if k!='recorded_utc'},'only wrapper recording time changed');return result
def construct(metadata):
 """Root invokes only after review; actual UTC observations occur here."""
 docs=preserved_documents(metadata);old=docs['collection'];outcome=docs['outcome'];polls=[];stamps=[]
 for role in ['poll1','poll2']:
  stamp=datetime.datetime.now(datetime.timezone.utc).isoformat();polls.append(replace_recorded_utc(docs[role],stamp));stamps.append(stamp)
 stamp=datetime.datetime.now(datetime.timezone.utc).isoformat();new=replace_recorded_utc(old,stamp);new['collections']=polls
 need(utc(outcome['finished_utc'])<=utc(stamps[0])<=utc(stamps[1])<=utc(stamp),'actual fresh wrapper construction after outcome; no inferred historical time')
 restored=copy.deepcopy(new);restored['recorded_utc']=old['recorded_utc'];restored['collections']=[docs['poll1'],docs['poll2']];need(restored==old,'all original actual values conserved')
 outputs={str(DEST/'poll-001.json'):encode(polls[0]),str(DEST/'poll-002.json'):encode(polls[1]),str(DEST/'tool-terminal-collection.json'):encode(new)}
 provenance={'schema':'promotion_v13_retry_failure_retained_return_recollection_v1','event_kind':'fresh root recording of already retained actual returns','original_inputs':FIXED,'original_recorded_utc':{'poll1':docs['poll1']['recorded_utc'],'poll2':docs['poll2']['recorded_utc'],'collection':old['recorded_utc']},'new_wrapper_recorded_utc':{'poll1':stamps[0],'poll2':stamps[1],'collection':stamp},'new_timestamps_are_original_call_return_instants':False,'original_clock_precision_recovered_or_inferred':False,'original_bytes_modified':False,'tool_invocation_repeated':False,'original_actual_arguments_results_session_order_conserved':True,'actual_session':85836,'actual_terminal_chunk':'f02e9f','actual_terminal_exit_code':1,'new_wrapper_files':{p:{'sha256':sha(raw),'bytes':len(raw)}for p,raw in outputs.items()},**FLAGS}
 outputs[str(DEST/'provenance.json')]=encode(provenance);return outputs
def main():
 parser=argparse.ArgumentParser();parser.add_argument('--source-sha256',required=True);args=parser.parse_args()
 need(sys.flags.isolated and sys.flags.ignore_environment and sys.flags.no_user_site and sys.flags.optimize==0 and sys.dont_write_bytecode,'isolated unoptimized root source')
 need(Path(__file__)==HERE/'recollect.draft01.py','fixed source path');read_fixed(str(Path(__file__)),args.source_sha256,limit=65536)
 metadata={ref['path']:read_fixed(ref['path'],ref['sha256'],ref['bytes'])for ref in FIXED.values()};outputs=construct(metadata)
 DEST.mkdir()
 for path,raw in outputs.items():
  with Path(path).open('xb')as stream:stream.write(raw)
 print(json.dumps({'fresh_retained_wrappers':{p:{'sha256':sha(raw),'bytes':len(raw)}for p,raw in outputs.items()},'actual_original_session':85836,'actual_original_terminal_exit_code':1,'tool_invocation_repeated':False,**FLAGS},sort_keys=True))
if __name__=='__main__':main()
