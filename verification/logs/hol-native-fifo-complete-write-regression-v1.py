"""Pure simulated-I/O regression; opens no FIFO and creates no proof process."""
from pathlib import Path
import ast,hashlib,json,types
P=Path(__file__).with_name('hol-native-fifo-complete-write-v1.py');source=P.read_text();tree=ast.parse(source)
fn=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='write_complete');results=[]
def case(name,outcomes,fail_check=None,fail_restore=None,expected_error=None):
 payload=b'a'*9347+b'\n';written=bytearray();checks=0;restores=0;events=list(outcomes);masks=[];state=dict(offset=0,calls=[],events=[])
 def write(fd,data):
  assert fd==77 and len(data)<=512
  out=events.pop(0)if events else len(data)
  if isinstance(out,BaseException):raise out
  n=min(out,len(data))if out>=0 else out
  if n>=0:written.extend(data[:n])
  return n
 def mask(how,blocked):
  nonlocal restores
  if how==0:
   assert blocked=={14,15};masks.append(True);return set()
  assert how==1 and blocked==set()and masks; masks.pop();restores+=1
  if restores==fail_restore:raise TimeoutError('pending handler after accounted write')
  return set()
 def check():
  nonlocal checks
  assert not masks;checks+=1
  if checks==fail_check:raise RuntimeError('identity/resource/deadline stop')
 env=dict(os=types.SimpleNamespace(write=write),signal=types.SimpleNamespace(pthread_sigmask=mask,SIG_BLOCK=0,SIG_SETMASK=1,SIGALRM=14,SIGTERM=15),time=types.SimpleNamespace(sleep=lambda n:None))
 exec(compile(ast.Module(body=[fn],type_ignores=[]),str(P),'exec'),env)
 caught=None
 try:env['write_complete'](77,payload,512,state,check)
 except BaseException as e:caught=type(e).__name__
 assert caught==expected_error,(name,caught,expected_error)
 assert state['offset']==len(written)and bytes(written)==payload[:state['offset']]and not masks
 if caught is None:assert bytes(written)==payload and written.count(b'\n')==1
 else:assert state['offset']<len(payload)or fail_restore is not None
 results.append(dict(name=name,error=caught,bytes_accounted=state['offset'],write_calls=len(state['calls']),events=state['events'],complete=state['offset']==len(payload)))
case('normal_chunked_request',[])
case('short_writes',[37,11,1,500,2])
case('EINTR_then_success',[InterruptedError(),InterruptedError()])
case('EAGAIN_then_success',[BlockingIOError(),BlockingIOError()])
case('mixed_short_interrupted',[17,InterruptedError(),BlockingIOError(),0,31])
case('stop_before_first_write',[],fail_check=1,expected_error='RuntimeError')
case('stop_after_partial_prefix',[],fail_check=3,expected_error='RuntimeError')
case('pending_stop_after_first_write',[],fail_restore=1,expected_error='TimeoutError')
case('pending_stop_after_terminal_newline',[],fail_restore=19,expected_error='TimeoutError')
case('write_error_preserves_prefix',[50,OSError('closed endpoint')],expected_error='OSError')
print(json.dumps(dict(status='simulated_complete_write_regression_passed',source_sha256=hashlib.sha256(P.read_bytes()).hexdigest(),cases=results),indent=2))
