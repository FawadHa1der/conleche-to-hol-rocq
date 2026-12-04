#!/usr/bin/env python3
"""Read-only prerequisite replay and phase preflight, never a native launcher.

Both externally anchored completed default-build audits must be present and
independently reproducible before any output is created. This bounded first
coordinator step does not claim later helpers/generation/ELF/fixtures are ready.
"""
import sys
sys.dont_write_bytecode=True
import argparse
import datetime
import hashlib
import importlib.util
import json
from pathlib import Path
import types

CLOUD=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
RUNTIME_SHA='c9d354c6e4269149c2cb17c3c563088230ca01dc7881e6caf8deb3a25d1852f1'

def sha(path):
    with Path(path).open('rb') as stream:return hashlib.file_digest(stream,'sha256').hexdigest()

_runtime_bytes=(CLOUD/'native_followon_runtime_v1.py').read_bytes()
if hashlib.sha256(_runtime_bytes).hexdigest()!=RUNTIME_SHA:raise RuntimeError('runtime source changed')
r=types.ModuleType('native_followon_coordinator_runtime');r.__file__=str(CLOUD/'native_followon_runtime_v1.py')
exec(compile(_runtime_bytes,r.__file__,'exec'),r.__dict__)
SELF_SHA=sha(__file__)
RECIPE_SHA='08b4b3bede63a8be1e55bec2f1bb278f57236232b2a3eccac379a331f48f9d90'

PHASES=[
 {'id':'standalone_conleche_test_library','depends':[],'resource_proposal':{'rss_gib':16,'timeout_seconds':43200},
  'commands':['lake --no-cache test','identical test targets with --no-build --rehash'],
  'required_outputs':['complete ConLecheTests artifacts','authentic traces','warning/admission review']},
 {'id':'conagua_additional_helpers_and_freshness','depends':[],'resource_proposal':{'rss_gib':16,'timeout_seconds':43200},
  'commands':['scripts/lake --no-cache --rehash build ConAgua.Checker.Prog ConAgua.Checker.ProgTab ConAgua.Checker.ProgI ConAgua.Compiler.Run ConAgua.Compiler.Abi ConAgua.AsmFile.CrossCheck ConAgua.E2E.Check ConRon.Dump.Pins romgen e2e-l e2e-ref e2e-diff','identical explicit roots with --no-build --rehash'],
  'required_outputs':['helper executable hashes and dependency closure','authentic target traces','no-warning or independent warning review']},
 {'id':'reasons_generation_crosscheck','depends':['conagua_additional_helpers_and_freshness'],'resource_proposal':{'rss_gib':8,'timeout_seconds':1800},
  'commands':['python3 -I -B scripts/reasons.py --check','scripts/lake env lean --run ConAgua/Checker/AsmEmit.lean FRESH/checker.s','romgen FRESH/pins.bin 3','scripts/lake env lean --run ConAgua/AsmFile/CrossCheck.lean FRESH/checker.s'],
  'required_outputs':['retained generated files','exact committed checker.s and pins.bin equality','parser/reasons raw receipts']},
 {'id':'committed_regenerated_elf','depends':['reasons_generation_crosscheck'],'resource_proposal':{'rss_gib':2,'timeout_seconds':300},
  'commands':['exact no-default-config Clang wrapper -std=gnu23 -O2 -pthread -o checker main.c checker.s, twice at same private paths'],
  'required_outputs':['both ELF bytes equal','full dynamic dependency inventory','raw readelf and disassembly','PIE/symbol/decline mapping']},
 {'id':'assembler_regression','depends':['reasons_generation_crosscheck'],'resource_proposal':{'rss_gib':2,'timeout_seconds':300},
  'commands':['as checker.s -o checker.o','objdump -d -M att -j .text checker.o','pinned comparison on retained raw output'],
  'required_outputs':['nonzero exact instruction count','all discrepancy records','no claim about resolved branch/call targets']},
 {'id':'fresh_fixture_staging','depends':[],'resource_proposal':None,'commands':[],
  'required_outputs':['810 complete source-byte hashes','681 safe fresh decompressed streams and hashes','47 unlabelled identities','zero cache reuse']},
 {'id':'expected634','depends':['committed_regenerated_elf','fresh_fixture_staging'],'resource_proposal':{'rss_gib':8,'timeout_seconds':'child10/300/900 plus outer30'},
  'commands':['634 separately pinned native raw-outcome jobs; no --jobs argument'],
  'required_outputs':['634 unique canonical runner receipts and raw outcomes','all134/124 abnormal observations explicit','independent resource/process/input/output audit']},
 {'id':'broader681','depends':['conagua_additional_helpers_and_freshness','committed_regenerated_elf','fresh_fixture_staging'],'resource_proposal':{'rss_gib':8,'timeout_seconds':'native60/reference120 plus outer30'},
  'commands':['generate check and check_np artifacts','2724 serial raw outcomes','24 differential and12 interpreter diagnostic samples'],
  'required_outputs':['1362 entry comparisons','exact no-prelude reference mode','stage-sensitive classifier review','all sample exclusions','independent raw evidence audit']}
]

def reaudit(phase,audit):
    filename='review_native_conleche_v2.py' if phase=='conleche' else 'review_native_conagua.py'
    module=r.load_pinned('native_prerequisite_'+phase,CLOUD/filename,r.protocol.AUDITOR_SHA[phase])
    # Existing auditors perform only read-only Git probes and byte verification.
    return module.audit(Path(audit['receipt']),audit['receipt_sha256'])

def prerequisites(descriptors):
    r.require(type(descriptors) is dict and set(descriptors)=={'conleche','conagua'},'both actual default-build audits required before output')
    anchors={};audits={}
    # Check both presence/hash/schema first. In particular no bulk replay starts
    # when conagua is missing, and no source-review report can substitute for it.
    for phase in ('conleche','conagua'):
        item=descriptors[phase]
        r.require(type(item) is dict and set(item)=={'path','sha256'},'actual audit file descriptor required')
        raw=r.read_verified(item['path'],item['sha256']);anchors[phase]={'raw':raw,'sha256':item['sha256']}
        audits[phase]=r.protocol.strict_json(raw)
    r.protocol.check_prerequisite_summaries(anchors)
    for phase in ('conleche','conagua'):
        actual=reaudit(phase,audits[phase])
        r.require(actual==audits[phase],'completed default-build audit did not reproduce exactly: '+phase)
    for item in descriptors.values():r.verified_file(item['path'],item['sha256'])
    return {phase:{'audit_sha256':descriptors[phase]['sha256'],'receipt':audits[phase]['receipt'],
                   'receipt_sha256':audits[phase]['receipt_sha256'],'review_script_sha256':audits[phase]['review_script_sha256']}
            for phase in ('conleche','conagua')}

def prepare(descriptors,output):
    r.require(sha(__file__)==SELF_SHA and sha(CLOUD/'native_followon_runtime_v1.py')==RUNTIME_SHA,'coordinator controls changed')
    r.reject_overrides(__import__('os').environ)
    output=r.safe(output)
    r.require(output.is_relative_to(r.PROOF/'native-followon-preflight-v1') and output!=r.PROOF/'native-followon-preflight-v1','preflight output outside root')
    r.require(not output.exists() and not output.is_symlink(),'fresh absent preflight output required')
    verified=prerequisites(descriptors)
    r.verified_file(CLOUD/'native-followon-source-recipe-v1.json',RECIPE_SHA)
    r.protocol.read_pinned_catalogue()
    report={'schema':'native_followon_default_build_preflight_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
            'status':'default_build_audits_revalidated_later_phases_pending','prerequisites':verified,
            'coordinator_sha256':SELF_SHA,'runtime_sha256':RUNTIME_SHA,'protocol_sha256':r.PROTOCOL_SHA,
            'runner_sha256':r.RUNNER_SHA,'recipe_sha256':RECIPE_SHA,'catalogue_sha256':r.protocol.CATALOGUE_SHA,
            'phases':PHASES,'reserve_gib':7,'resource_caps_are_unapproved_proposals':True,
            'no_implicit_reuse_or_skip':True,'native_commands_started':0,'runtime_phase_launcher_implemented':False,
            'later_artifact_provenance_verified':False,'actual_fixture_evidence_authenticated':False,
            'execution_authorization':False,'ready':False,'proof_acceptance':False,'full_port_complete':False}
    # Every prerequisite above is read-only. First mutation is here.
    output.mkdir(parents=False,exist_ok=False)
    with (output/'preflight.json').open('x') as stream:
        json.dump(report,stream,indent=2,sort_keys=True);stream.write('\n')
    return report

def main():
    parser=argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    for phase in ('conleche','conagua'):
        parser.add_argument('--'+phase+'-audit',required=True);parser.add_argument('--'+phase+'-audit-sha256',required=True)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    descriptors={phase:{'path':getattr(args,phase+'_audit'),'sha256':getattr(args,phase+'_audit_sha256')} for phase in ('conleche','conagua')}
    prepare(descriptors,args.output)

if __name__=='__main__':main()
