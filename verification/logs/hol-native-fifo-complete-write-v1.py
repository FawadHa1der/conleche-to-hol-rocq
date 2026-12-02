"""Bounded nonblocking writer; callers supply identity/resource/deadline checks.
No descriptor is opened here. The terminal newline is part of the payload and
is never repeated after an acknowledged write. State survives checked stops.
"""
import os,signal,time

def write_complete(fd,payload,pipe_buf,state,check):
 assert isinstance(payload,bytes)and pipe_buf>0
 assert state['offset']==0 and state['calls']==[] and state['events']==[]
 while state['offset']<len(payload):
  check()
  chunk=payload[state['offset']:state['offset']+pipe_buf]
  # Defer only our timeout/termination handlers across the nonblocking syscall
  # plus accounting. An already completed write is recorded before a pending
  # handler can raise; all blocking waits and external checks remain unmasked.
  mask=signal.pthread_sigmask(signal.SIG_BLOCK,{signal.SIGALRM,signal.SIGTERM})
  retry=False
  try:
   try:n=os.write(fd,chunk)
   except InterruptedError:state['events'].append(dict(offset=state['offset'],event='EINTR'));retry=True
   except BlockingIOError:state['events'].append(dict(offset=state['offset'],event='EAGAIN'));retry=True
   else:
    assert 0<=n<=len(chunk),('invalid write count',n,len(chunk))
    state['calls'].append(dict(offset=state['offset'],requested=len(chunk),count=n))
    state['offset']+=n
    retry=n==0
  finally:signal.pthread_sigmask(signal.SIG_SETMASK,mask)
  if retry:time.sleep(.05)
 assert state['offset']==len(payload)
