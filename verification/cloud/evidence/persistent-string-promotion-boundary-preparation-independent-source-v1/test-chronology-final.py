"""True-byte fictional metadata routing witness; prepare is never reached or substituted."""
import contextlib,hashlib,io,json,tempfile,types
from pathlib import Path
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-independent-source-v1')
source=(H/'draft-source-03.py').read_bytes();assert hashlib.sha256(source).hexdigest()=='6812dc9e246a508b648ba0c420ac0aabf7a02f81a72e64cb21863808712d54ac'
results=[]
for label,issued in [('before_source_clearances','2000-01-01T00:00:00+00:00'),('future_provenance','9999-01-01T00:00:00+00:00')]:
 with tempfile.TemporaryDirectory(prefix='capture-chronology-fiction-',dir='/tmp') as tmp:
  T=Path(tmp);n={'__name__':'_chronology_witness','__file__':str(H/'draft-source-03.py')};exec(compile(source,str(H/'draft-source-03.py'),'exec'),n)
  # Relocate source metadata fixtures and hash constants only; production function bodies are unchanged.
  for name in ('SELF','REQUEST','RUNNER_REVIEW','BINDING','MATERIALIZER','MATERIALIZER_REVIEW'):n[name]=T/(name+'.fixture')
  n['ATTEMPT']=T/'attempt';n['DEST']=T/'outputs'
  def put(p,raw):p.write_bytes(raw);return hashlib.sha256(raw).hexdigest()
  def record(p,value):return put(p,n['encode'](value))
  source_sha=put(n['SELF'],source)
  # This witness stops at finite-count preflight, before source compilation or any selected input.
  n['MATERIALIZER_SHA']=put(n['MATERIALIZER'],b'# fictional source never compiled\n')
  binding={k:None for k in n['BINDING_FIELDS'].split()};binding.update(schema='persistent_string_promotion_v8_boundary_bindings_v1',issuer='root',recorded_utc='2025-01-01T00:00:00+00:00',input_refs={},proof_acceptance=False,full_port_complete=False)
  n['BINDING_SHA']=record(n['BINDING'],binding)
  review={'issuer':'root','recorded_utc':'2025-01-02T00:00:00+00:00','source_review_passed':True,'blocking_findings':[],'checked_files':{str(n['MATERIALIZER']):n['MATERIALIZER_SHA']},'proof_acceptance':False,'full_port_complete':False}
  n['MATERIALIZER_REVIEW_SHA']=record(n['MATERIALIZER_REVIEW'],review)
  runner=dict(review);runner['checked_files']={str(n['SELF']):source_sha,str(n['MATERIALIZER']):n['MATERIALIZER_SHA'],str(n['MATERIALIZER_REVIEW']):n['MATERIALIZER_REVIEW_SHA']}
  runner_sha=record(n['RUNNER_REVIEW'],runner)
  req={'schema':'persistent_string_promotion_boundary_preparation_root_disposition_v1','issuer':'root','issued_utc':issued,'source':n['ref'](n['SELF'],source_sha),'binding':n['ref'](n['BINDING'],n['BINDING_SHA']),'materializer':n['ref'](n['MATERIALIZER'],n['MATERIALIZER_SHA']),'materializer_root_source_review':n['ref'](n['MATERIALIZER_REVIEW'],n['MATERIALIZER_REVIEW_SHA']),'runner_root_source_review':n['ref'](n['RUNNER_REVIEW'],runner_sha),'proof_acceptance':False,'full_port_complete':False}
  request_sha=record(n['REQUEST'],req);n['sys']=types.SimpleNamespace(argv=[str(n['SELF']),source_sha,request_sha])
  printed=io.StringIO()
  with contextlib.redirect_stdout(printed):code=n['main']()
  out=json.loads(printed.getvalue());assert code==1 and out['declared_input_refs'] is None and 'request chronology' in out['error']['message']
  assert not out['full_production_prepare_returned']and not out['fixed_outputs_complete']and not n['DEST'].exists()
  results.append({'name':label,'issued_utc':issued,'source_clearance_and_binding_times':'2025-01-01 and 2025-01-02 UTC','request_passed_chronology_stage':False,'refusal_stage':'root request chronology before finite input declaration','full_prepare_called':False,'outputs_created':False,'exit_code':code})
result={'schema':'persistent_string_promotion_capture_request_chronology_witness_v1','reviewed_source_sha256':hashlib.sha256(source).hexdigest(),'cases':results,'scope':'Real disposable metadata files with true hashes; fixed path and SHA constants relocated solely for fixtures. Main, metadata readers, validators and physical preflight bodies are unchanged. No full_prepare substitution or call. No selected actual inputs. Demonstrates provenance chronology regression is closed by final source; does not claim completed capture or gate admission.','required_resolution':'Root clarified issuance must be no later than runner start and no earlier than both source-clearance timestamps and binding recorded_utc; no TTL required.','actual_binding_read':False,'proof_acceptance':False,'full_port_complete':False}
p=H/'final-chronology-regression.json';p.open('x').write(json.dumps(result,sort_keys=True,indent=2)+'\n');print(hashlib.sha256(p.read_bytes()).hexdigest())
