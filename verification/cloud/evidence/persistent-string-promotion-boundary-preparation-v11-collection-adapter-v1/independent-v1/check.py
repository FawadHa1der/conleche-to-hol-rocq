"""Independent source inspection and fictional tests of exactly four pure helpers."""
import ast, builtins, copy, datetime, hashlib, io, json, math, pathlib, types
import _strptime
HERE=pathlib.Path(__file__).parent
SOURCE=HERE.parent/'recollect.draft01.py'
EXPECTED='689a59a9e6bd0939ad24c0c7e1980f0fa22cb433022d7e6bc148963626348547'
raw=SOURCE.read_bytes(); tree=ast.parse(raw)
checks=[]; rejected=[]; guards=[]
def check(value,label):
    if not value: raise AssertionError(label)
    checks.append(label)
def reject(fn,label):
    try: fn()
    except (ValueError,TypeError,UnicodeError,AttributeError): rejected.append(label); checks.append(label)
    else: raise AssertionError('accepted: '+label)
def forbidden(*args,**kwargs):
    guards.append('forbidden capability'); raise AssertionError('forbidden capability')
check(hashlib.sha256(raw).hexdigest()==EXPECTED,'selected source SHA256')
check(len(raw)==8922,'selected source byte length')
defs={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
allowed=['need','strict','utc','clock_text','replace_recorded_utc']
check(all(n in defs for n in allowed),'exact pure helper extraction available')
extracted=ast.Module(body=[defs[n] for n in allowed],type_ignores=[])
check(not any(isinstance(n,(ast.Import,ast.ImportFrom)) for n in ast.walk(extracted)),'extracted helper bodies import nothing')
check(not ({n.id for n in ast.walk(extracted) if isinstance(n,ast.Name)} & {'construct','main','read_fixed','preserved_documents','open','Path','os','sys'}),'extracted helpers have no forbidden named capability')
check(not any(isinstance(n,ast.Attribute) and n.attr in {'now','utcnow','open','read_bytes','stat','lstat','write_bytes'} for n in ast.walk(extracted)),'extracted helpers have no time observation or IO attribute')
class FictionalDateTime(datetime.datetime):
    now=classmethod(forbidden)
    utcnow=classmethod(forbidden)
safe_datetime=types.SimpleNamespace(datetime=FictionalDateTime,timedelta=datetime.timedelta,timezone=datetime.timezone)
ns={'json':json,'math':math,'copy':copy,'datetime':safe_datetime}
ns.update({n:forbidden for n in ['construct','main','read_fixed','preserved_documents']})
exec(compile(extracted,str(SOURCE)+':pure-helper-extract','exec'),ns)
old_open=builtins.open; old_io_open=io.open
try:
    builtins.open=forbidden; io.open=forbidden
    strict=ns['strict']; utc=ns['utc']; clock=ns['clock_text']; replace=ns['replace_recorded_utc']
    check(strict(b'{"a":[1,true,null,1.25],"b":"fictional"}')=={'a':[1,True,None,1.25],'b':'fictional'},'strict fictional nested valid JSON')
    for value,label in [(b'{"a":1,"a":2}','duplicate top key'),(b'{"x":{"a":1,"a":2}}','duplicate nested key'),(b'NaN','NaN'),(b'Infinity','Infinity'),(b'-Infinity','negative Infinity'),(b'1e9999','overflowing float'),(b'\xff','invalid UTF8'),(b'{','malformed JSON')]: reject(lambda v=value:strict(v),'strict rejects '+label)
    for value in ['2001-02-03T04:05:06+00:00','2001-02-03T04:05:06.123456+00:00','2001-02-03T04:05:06Z']:
        check(utc(value).utcoffset()==datetime.timedelta(0),'UTC accepts fictional '+value)
    for value in ['2001-02-03T04:05:06+01:00','2001-02-03T04:05:06','2001-02-03 04:05:06 UTC','bad',None,True,1]: reject(lambda v=value:utc(v),'UTC rejects '+repr(value))
    check(clock('2001-02-03 04:05:06 UTC').isoformat()=='2001-02-03T04:05:06+00:00','clock exact fictional seconds become zero fractional UTC')
    for value in ['2001-2-03 04:05:06 UTC','2001-02-3 04:05:06 UTC','2001-02-03 4:05:06 UTC','2001-02-03 04:05:06.1 UTC','2001-02-03T04:05:06+00:00','2001-02-03 04:05:06 GMT','2001-02-30 04:05:06 UTC',' 2001-02-03 04:05:06 UTC','2001-02-03 04:05:06 UTC ',None,False]: reject(lambda v=value:clock(v),'clock rejects '+repr(value))
    original={'recorded_utc':'2001-02-03 04:05:06 UTC','tool':'fictional','arguments':{'session_id':42},'tool_result':{'output':'fictional only','values':[1,2]}}
    before=copy.deepcopy(original); stamp='2001-02-04T04:05:06.123456+00:00'; result=replace(original,stamp)
    check(original==before,'replacement does not mutate fictional original')
    check(result['recorded_utc']==stamp,'replacement uses supplied fictional UTC stamp exactly')
    check({k:v for k,v in result.items() if k!='recorded_utc'}=={k:v for k,v in original.items() if k!='recorded_utc'},'replacement preserves every other fictional field')
    check(result is not original and result['arguments'] is not original['arguments'] and result['tool_result'] is not original['tool_result'],'replacement deepcopies nested fictional values')
    result['tool_result']['values'].append(3)
    check(original==before,'mutating replacement cannot alter fictional original')
    for value in ['2001-02-04T04:05:06+01:00','2001-02-04T04:05:06','bad',None]: reject(lambda v=value:replace(original,v),'replacement rejects '+repr(value))
finally:
    builtins.open=old_open; io.open=old_io_open
check(guards==[],'no forbidden IO, actual clock, reader, construct, main or preserved-documents call')
def segment(name): return ast.get_source_segment(raw.decode(),defs[name])
construct=segment('construct'); main=segment('main'); reader=segment('read_fixed'); preserved=segment('preserved_documents')
check(construct.count('datetime.datetime.now(datetime.timezone.utc).isoformat()')==2 and "for role in ['poll1','poll2']" in construct,'static construct has one serial observation per two polls and one for top collection')
check("utc(outcome['finished_utc'])<=utc(stamps[0])<=utc(stamps[1])<=utc(stamp)" in construct,'static chronology rejects backwards clock and pre-outcome observations')
check("need(restored==old,'all original actual values conserved')" in construct,'static original full collection restoration equality')
check("new_timestamps_are_original_call_return_instants':False" in construct and "original_clock_precision_recovered_or_inferred':False" in construct,'static provenance distinguishes fresh observations from historical receipt instants')
check("tool_invocation_repeated':False" in construct and not any(isinstance(n,ast.Name) and n.id in {'subprocess','requests','socket'} for n in ast.walk(defs['construct'])),'static construct contains no tool or process invocation')
check(all("DEST/'"+p+"'" in construct for p in ['poll-001.json','poll-002.json','tool-terminal-collection.json','provenance.json']),'static exact four fixed output names')
check("DEST.mkdir()" in main and ".open('xb')" in main,'static exclusive destination and file creation')
check("limit=16*2**20" in reader and "raw=stream.read(limit+1)" in reader and 'len(raw)<=limit' in reader,'static fixed metadata reader bounded to sixteen MiB')
check('identity(os.fstat(stream.fileno()))==identity(before)' in reader and 'identity(p.lstat())==identity(before)' in reader and "for name,expected in parents.items()" in reader,'static before/open/after leaf and ancestor checks')
check("sha(raw)==digest" in reader and "before.st_nlink==1" in reader and 'expected_bytes' in reader,'static exact digest, known length and single-link requirement')
check("set(metadata)=={r['path']for r in FIXED.values()}" in preserved and "len(raw)==ref['bytes']and sha(raw)==ref['sha256']" in preserved,'static exact five original metadata descriptors')
check("old['collections']==polls" in preserved and "old['start']==docs['start']" in preserved,'static original start and ordered two polls joined exactly')
check("for key in ['tool','arguments','tool_result']" in preserved and "old[key]==polls[-1][key]" in preserved,'static terminal fields preserve raw retained tool arguments/results')
report={'schema':'independent_retained_return_adapter_source_review_v1','selected_source':{'path':str(SOURCE),'sha256':EXPECTED,'bytes':len(raw)},'review_scope':'Source inspection and fictional pure-helper tests only. Explicit root-authorized fresh recollection, not recovery of historical subsecond precision.','result':'pass within stated source-only scope','checks':checks,'check_count':len(checks),'semantic_rejection_count':len(rejected),'rejected_cases':rejected,'tested_helpers':['strict','utc','clock_text','replace_recorded_utc'],'source_only_functions':['read_fixed','preserved_documents','construct','main'],'forbidden_call_attempts':guards,'actual_metadata_read_by_test':False,'actual_adapter_executed':False,'actual_clock_observed':False,'actual_runtime_or_failure_verified':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False,'limitations':['No actual adapter invocation or generated outputs reviewed. Root alone executes after source review.','The five original metadata pins are inspected in source; this independent test does not read or semantically validate those actual documents.','Reader filesystem behavior is inspected statically; no filesystem race or physical payload test is claimed.'],'source_citations':{n:{'line':defs[n].lineno,'end_line':defs[n].end_lineno,'body_sha256':hashlib.sha256(segment(n).encode()).hexdigest()} for n in ['strict','utc','clock_text','read_fixed','preserved_documents','replace_recorded_utc','construct','main']}}
(HERE/'review.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
review_raw=(HERE/'review.json').read_bytes()
print(json.dumps({'checks':len(checks),'semantic_rejections':len(rejected),'forbidden_call_attempts':guards,'review':{'path':str(HERE/'review.json'),'sha256':hashlib.sha256(review_raw).hexdigest(),'bytes':len(review_raw)},'full_port_complete':False},sort_keys=True))
