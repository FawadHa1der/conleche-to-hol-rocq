import os,signal,time,json,sys
pid=os.fork()
if pid==0:
 signal.signal(signal.SIGTERM,signal.SIG_IGN)
 raw=open('/proc/self/stat').read();fields=raw[raw.rfind(')')+2:].split()
 open(sys.argv[1],'w').write(json.dumps({'pid':os.getpid(),'start_ticks':int(fields[19])}))
 time.sleep(30)
else:
 time.sleep(30)
