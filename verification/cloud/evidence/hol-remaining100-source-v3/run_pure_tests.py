"""Repository metadata and temporary fictional fixtures only; no actual tools."""
import io
import json
import os
from pathlib import Path
import sys
import unittest

ROOT=Path(__file__).resolve().parents[2]
FORBIDDEN=('/workspace/.proof-native','/proc')
attempts=[]
def isolated(event,args):
    if event in ('subprocess.Popen','os.system','os.fork','os.forkpty','os.posix_spawn','os.posix_spawnp'):
        attempts.append([event,str(args)[:200]])
        raise AssertionError('process launch prohibited in source fixture suite')
    if event in ('open','os.scandir','os.listdir') and args and isinstance(args[0],(str,bytes,os.PathLike)):
        path=os.fsdecode(args[0])
        absolute=os.path.abspath(path)
        if any(absolute==p or absolute.startswith(p+'/')for p in FORBIDDEN):
            attempts.append([event,absolute])
            raise AssertionError('actual proof/process path prohibited: '+absolute)
sys.addaudithook(isolated)
sys.dont_write_bytecode=True
sys.path.insert(0,str(ROOT))
import test_hol_remaining100_v3 as tests

output=io.StringIO()
result=unittest.TextTestRunner(stream=output,verbosity=2).run(unittest.defaultTestLoader.loadTestsFromModule(tests))
print(output.getvalue())
print(json.dumps({'scope':'source-only temporary fixtures and retained repository metadata',
 'tests_run':result.testsRun,'failures':len(result.failures),'errors':len(result.errors),
 'blocked_actual_access_attempts':attempts,'actual_producer_executed':False,
 'actual_auditor_executed':False,'actual_proof_tools_executed':False,
 'actual_current_toolchain_bytes_authenticated':False,'proof_acceptance':False,
 'full_port_complete':False},sort_keys=True))
sys.exit(0 if result.wasSuccessful()and not attempts else 1)
