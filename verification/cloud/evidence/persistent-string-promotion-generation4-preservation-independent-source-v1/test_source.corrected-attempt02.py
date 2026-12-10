"""Independent source/retained-terminal and tiny-owned-archive checks. No real preservation main."""
import ast,copy,gzip,hashlib,json,os,stat,tarfile,tempfile,zlib
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-generation4-preservation-source-v1';HERE=Path(__file__).parent
checked={};checks=[]
def source(path,digest):
    p=Path(path);assert 0<=p.stat().st_size<=64*2**20;raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==digest,str(p);checked[str(p)]=digest;return raw
def yes(name,fn):
    assert fn()is not False,name;checks.append({'name':name,'expected':'pass','passed':True})
def no(name,fn):
    try:fn()
    except (ValueError,RuntimeError,KeyError,TypeError,AssertionError,FileExistsError,zlib.error)as e:checks.append({'name':name,'expected':'refuse','passed':True,'error_type':type(e).__name__,'error':str(e)})
    else:raise AssertionError(name+' unexpectedly passed')
worker=source(H/'worker.py','29b8c64d8e1484392c6e322278664f100aeac55b60a05087ea9684a6b342d180')
old=source(E/'preserve-persistent-string-promotion-generation3-failure-v1.py','9e19cd84afd8f23ba7663f218b66716dff8a80c38761192d1a44e49b0c056975')
post=source(E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py','35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3')
wt,ot,pt=map(ast.parse,(worker,old,post));defs=lambda t:{n.name:n for n in t.body if isinstance(n,ast.FunctionDef)};wd,od,pd=map(defs,(wt,ot,pt));dump=lambda n:ast.dump(n,include_attributes=False)
for name in ('need','sha','read','save','row','inventory','complete_gzip'):yes('predecessor helper exact AST '+name,lambda name=name:dump(wd[name])==dump(od[name]))
for name in ('require','canon','same','strict_json','integer','utc','no_acceptance'):yes('pure post helper exact AST '+name,lambda name=name:dump(wd[name])==dump(pd[name]))
expected=ast.get_source_segment(post.decode(),pd['validate_collection'])
replacements=[('def validate_collection(', 'def validate_failed_collection('),('hol_remaining100_completed_audit_actual_tool_terminal_collection_v1','persistent_string_promotion_recovery_actual_tool_terminal_collection_v1'),("args['workdir'] == ROOT","args['workdir'] == str(ROOT)"),("result['exit_code'] == 0","result['exit_code'] == 1"),('no successful actual terminal return','no exact failed actual terminal return'),("canon(outcome) + '\\n'","json.dumps({key:outcome[key] for key in OUTCOME_ORDER},allow_nan=False) + '\\n'")]
for a,b in replacements:assert expected.count(a)==1,a;expected=expected.replace(a,b)
yes('full terminal validator only six explicit source adaptations',lambda:dump(ast.parse(expected).body[0])==dump(wd['validate_failed_collection']))
W={'__name__':'_independent_source_only','__file__':str(H/'worker.py')};exec(compile(worker,str(H/'worker.py'),'exec'),W)
yes('exact thirteen-key frozen outer encoding order',lambda:W['OUTCOME_ORDER']=='schema started_utc finished_utc status outer_exit_code producer_exit_code outer_log command_argv expected_request_sha256 root_gate_path root_gate_sha256 proof_acceptance full_port_complete'.split())
root=json.loads(source(C/'persistent-string-promotion-v4-failure-root-metadata-disposition-v1.json','2bdb3f82886e4c18636a9c2da751b88e1aa78e24dd35dcde7a1e7e76d86eb318'))
def retained(original):
    d=root['retained_copies'][str(original)];return json.loads(source(d['path'],d['sha256']))
collection=retained(E/'persistent-string-promotion-gate-materialization-root-launch-v1/guard-tool-terminal-collection.json');outcome=retained(E/'persistent-string-promotion-actual-launch-v4/outer-outcome.json')
template=json.loads(source(E/'persistent-string-promotion-gate-materialization-source-v1/guard-command-template.json','9a503df6d5db5c1e4ea3d55101b4962553df06f7f6f0fb543896663186946311'));argv=list(template['argv']);argv[-1]='307a413960ba7deea3921d0dbb7e58af36ca9379bdb27fe5b5578f6dfe6d65a3'
fixed_returns=next(n for n in wd['main'].body if isinstance(n,ast.Expr)and isinstance(n.value,ast.Call)and isinstance(n.value.func,ast.Name)and n.value.func.id=='require'and any(isinstance(x,ast.Constant)and x.value=='complete fixed actual tool returns'for x in ast.walk(n)))
fixed_code=compile(ast.Module(body=[fixed_returns],type_ignores=[]),'<exact main actual-return census>','exec')
def packet(c,a=argv,o=outcome):
    W['validate_failed_collection'](c,a,o);exec(fixed_code,{**W,'collection':c})
yes('exact retained failed terminal four returns/session35992/exit1',lambda:packet(collection))
def changed(change):
    c=copy.deepcopy(collection);change(c);packet(c)
mutations=[('exit0 cannot preserve failed terminal',lambda c:c['tool_result'].update(exit_code=0)),('boolean actual exit is refused',lambda c:c['tool_result'].update(exit_code=True)),('absent actual exit',lambda c:c['tool_result'].pop('exit_code')),('late session in terminal',lambda c:c['tool_result'].update(session_id=35992)),('top arguments not final poll',lambda c:c.update(arguments=c['start']['arguments'])),('wrong exact dispatch',lambda c:c['start']['arguments'].update(cmd='wrong reviewed command')),('wrong dispatch cwd',lambda c:c['start']['arguments'].update(workdir='/tmp')),('tty dispatch',lambda c:c['start']['arguments'].update(tty=True)),('poll session differs',lambda c:c['collections'][0]['arguments'].update(session_id=1)),('poll input chars',lambda c:c['collections'][0]['arguments'].update(chars='x')),('omitted intermediate poll bound by exact chunk sequence',lambda c:c['collections'].pop(0)),('changed chunk identifier',lambda c:c['collections'][0]['tool_result'].update(chunk_id='other')),('early terminal',lambda c:c['start']['tool_result'].update(exit_code=1)),('negative elapsed seconds',lambda c:c['collections'][0]['tool_result'].update(wall_time_seconds=-1)),('NaN elapsed seconds',lambda c:c['collections'][0]['tool_result'].update(wall_time_seconds=float('nan'))),('boolean token count',lambda c:c['collections'][0]['tool_result'].update(original_token_count=True)),('old schema',lambda c:c.update(schema='hol_remaining100_completed_audit_actual_tool_terminal_collection_v1')),('extra collection field',lambda c:c.update(extra=False)),('collection proof acceptance',lambda c:c.update(proof_acceptance=True)),('complete flag missing',lambda c:c.update(direct_tool_terminal_collected=False)),('collection predates polls',lambda c:c.update(recorded_utc='2020-01-01T00:00:00+00:00'))]
for name,mutate in mutations:no(name,lambda mutate=mutate:changed(mutate))
def stdout_changed(raw):
    c=copy.deepcopy(collection)
    for call in [c['start'],*c['collections']]:call['tool_result']['output']=''
    c['collections'][-1]['tool_result']['output']=raw;c['tool_result']=c['collections'][-1]['tool_result'];packet(c)
no('sorted stdout differs from exact frozen insertion order',lambda:stdout_changed(json.dumps(outcome,sort_keys=True)+'\n'))
no('extra stdout line',lambda:stdout_changed('not an outcome\n'+json.dumps({k:outcome[k]for k in W['OUTCOME_ORDER']})+'\n'))
no('strict duplicate JSON key',lambda:W['strict_json']('{"a":1,"a":2}'))
no('strict infinite JSON number',lambda:W['strict_json']('{"a":1e999}'))
recipe=json.loads(source(H/'launch-recipe.json','e35bdef201dfc2511f25719981f174b23f1017847ffc10c18e62fe166f7eb0d9'));history=json.loads(source(H/'history.json','da6e07d00c6f1b8f022d90d716c8e216bfa374f8fe73e1db2ea53608a3ce9e9f'));pins=json.loads(source(H/'control-pins.json','56a85e5fad941469947f9b3efc411288ab3bfd58ab6fa4b0058f707dd012e27c'));census=json.loads(source(H/'metadata-census.json','81eaf472861597f04e1d1d409d8c3bf207665f84086fbee699251659ab7e8f80'));clar=json.loads(source(C/'persistent-string-promotion-v4-failure-root-metadata-clarification-v1.json','fd6562a9e19394f5da1eafb2ca149e58bf8899bd3a64d484db1a556aeb7f1362'))
yes('all266 worker controls equal pinned control-map',lambda:{str(p):h for p,h in W['PINS'].items()}==pins and len(pins)==266)
yes('history349 exact complete ordered census leaders',lambda:history['leaders']==census['derived_leaders']and len(history['leaders'])==349)
yes('history exact new113 and prior236 complete records',lambda:history['new_leaders']==census['new_leaders']and history['prior_leaders']==census['prior_leaders'])
yes('history exact clarified25 controls and required five additions',lambda:history['required_absent_pids']==clar['required_control_pids']and history['new_controls']==[81687,81689,81690,81691,81694])
yes('history excludes only persistent executor daemon599',lambda:history['excluded_persistent_executor']['pid']==599 if 'pid'in history['excluded_persistent_executor']else history['excluded_persistent_executor']['observation']['pid']==599)
yes('history no live absence or ordinary metadata job claim',lambda:history['fresh_current_absence_observed']is False and history['ordinary_jobs_added_for_metadata']is False and history['proof_acceptance']is False and history['full_port_complete']is False)
yes('recipe inert until root independent clearance and activation',lambda:all(recipe[k]is False for k in ('ready','execution_authorization','compiler_launch_authorized','actual_job_started','proof_acceptance','full_port_complete'))and all(recipe[k]is None for k in ('root_source_review','independent_source_review','actual_root_activation','actual_fresh_absence','actual_resources','actual_terminal_collection')))
yes('recipe unchanged600s2GiB7GiB policy and sharedlock',lambda:recipe['policy']=={'timeout_seconds':600,'rss_cap_bytes':2*2**30,'reserve_bytes':7*2**30,'sampling_seconds':0.1,'lock':'/workspace/.proof-linux/proof.lock'})
yes('recipe requires complete349 groups and25controls',lambda:recipe['future_root_admission']['fresh_complete_leader_scan_count']==349 and recipe['future_root_admission']['all_required_control_pids']==history['required_absent_pids'])
yes('recipe fresh9GiB headroom and2GiBdisk',lambda:recipe['future_root_admission']['minimum_effective_headroom_bytes']==9*2**30 and recipe['future_root_admission']['minimum_disk_free_bytes']==2*2**30)
yes('recipe complete279inputs retain every worker control',lambda:len(recipe['exact_input_sha256'])==279 and all(recipe['exact_input_sha256'].get(p)==h for p,h in pins.items()))
yes('all external declared command inputs selected',lambda:all(recipe['exact_input_sha256'].get(p)==h for p,h in census['declared_input_refs'].items()if not p.startswith(str(W['BUILD'])+'/')))
loader=source(recipe['loader']['path'],recipe['loader']['sha256']).decode();yes('worker exact checked-buffer isolated dispatch',lambda:recipe['worker_command_argv']==[recipe['python']['path'],'-I','-B','-c',loader,str(H/'worker.py'),checked[str(H/'worker.py')]]and loader==template['argv'][4])
runner_argv=recipe['runner_command_argv'];expected=[recipe['python']['path'],'-I','-B',recipe['runner']['path'],'--cwd',str(R),'--evidence',recipe['job_evidence_root'],'--timeout','600','--rss-gib','2','--reserve-gib','7','--lock',recipe['policy']['lock']]
for p in sorted(recipe['exact_input_sha256']):expected+=['--input',p]
for p in recipe['expected_output_paths']:expected+=['--output',p]
expected+=['--',*recipe['worker_command_argv']]
yes('runner exact full279inputs four outputs and worker command',lambda:runner_argv==expected)
yes('exclusive output set and no input-output overlap',lambda:recipe['expected_output_paths']==[str(W['DEST']/name)for name in ('inventory-before.json','inventory-after.json','whole-failed-generation.tar.gz','archive-manifest.json')]and not set(recipe['expected_output_paths'])&set(recipe['exact_input_sha256']))
def archive_block(fn):
    body=fn.body;start=next(i for i,n in enumerate(body)if isinstance(n,ast.Expr)and isinstance(n.value,ast.Call)and any(isinstance(x,ast.Constant)and x.value=='destination not fresh'for x in ast.walk(n)))
    end=next(i for i,n in enumerate(body)if isinstance(n,ast.Expr)and isinstance(n.value,ast.Call)and isinstance(n.value.func,ast.Name)and n.value.func.id=='save'and any(isinstance(x,ast.Constant)and x.value=='inventory-after.json'for x in ast.walk(n)))
    return body[start:end+1]
block=archive_block(wd['main']);yes('complete archive/write/readback body AST conserved',lambda:[dump(n)for n in block]==[dump(n)for n in archive_block(od['main'])])
fixture_def=ast.parse('def owned_archive(controls):\n before=inventory(controls)\n return None').body[0];fixture_def.body=fixture_def.body[:1]+copy.deepcopy(block)+ast.parse('return before,archive,archive_sha,seen,total,padding').body
fixture_code=compile(ast.fix_missing_locations(ast.Module(body=[fixture_def],type_ignores=[])),'<unchanged production archive block, disposable paths>','exec')
def archive_test():
    with tempfile.TemporaryDirectory(prefix='g4-independent-archive-')as td:
        root=Path(td);build=root/'build';build.mkdir();(build/'empty').mkdir();(build/'nested').mkdir();(build/'nested'/'bytes.bin').write_bytes(bytes(range(256))*8193);(build/'empty-file').write_bytes(b'');control=root/'control.json';control.write_text('{"fictional":true}\n');dest=root/'preserved'
        ns={'__name__':'_fresh_owned_fixture','__file__':str(H/'worker.py')}
        exec(compile(worker,str(H/'worker.py'),'exec'),ns)
        ns.update(BUILD=build,DEST=dest,OWNED_ROOT=root)
        helpers=('need','sha','read','save','row','inventory','complete_gzip')
        assert all(ns[name].__globals__ is ns for name in helpers)
        assert ns['BUILD']==root/'build' and ns['DEST']==root/'preserved'
        assert ns['BUILD'].is_relative_to(root) and ns['DEST'].is_relative_to(root)
        for name in ('sha','read','save','row','inventory','complete_gzip'):ns['_original_'+name]=ns[name]
        wrappers="""
def _owned_path(path):
    p=Path(path)
    need(p.is_absolute() and p.is_relative_to(OWNED_ROOT),'fixture path outside owned root before metadata or byte IO')
    need(p.resolve(strict=False).is_relative_to(OWNED_ROOT),'fixture resolved path outside owned root')
    return p
def sha(path):return _original_sha(_owned_path(path))
def read(path):return _original_read(_owned_path(path))
def save(path,value):return _original_save(_owned_path(path),value)
def row(path):return _original_row(_owned_path(path))
def inventory(controls):
    need(BUILD==OWNED_ROOT/'build' and DEST==OWNED_ROOT/'preserved','fixture BUILD/DEST drift')
    _owned_path(BUILD);_owned_path(DEST)
    controls={_owned_path(p)for p in controls}
    result=_original_inventory(controls)
    for value in result.values():_owned_path(value['path'])
    return result
def complete_gzip(path):return _original_complete_gzip(_owned_path(path))
"""
        exec(compile(wrappers,'<owned-path guards>','exec'),ns)
        assert all(ns[name].__globals__ is ns for name in helpers)
        for name in ('sha','read','row','complete_gzip'):
            no('owned fixture rejects actual BUILD at '+name,lambda name=name:ns[name](W['BUILD']))
        no('owned fixture rejects actual BUILD control',lambda:ns['inventory']({W['BUILD']}))
        no('owned fixture rejects actual BUILD write',lambda:ns['save'](W['BUILD']/'forbidden.json',{}))
        exec(fixture_code,ns)
        before,archive,h,seen,total,padding=ns['owned_archive']({control})
        assert len(before)==6 and seen==set(before)and ns['sha'](archive)==h and total%10240==0 and padding>=1024
        no('archive destination cannot overwrite',lambda:ns['owned_archive']({control}))
        original=archive.read_bytes();assert ns['complete_gzip'](archive)[0]==total
        for label,b in [('gzip trailing byte',original+b'x'),('gzip concatenated member',original+gzip.compress(b'fake')),('gzip truncated trailer',original[:-1]),('gzip CRC corrupt',original[:-8]+bytes([original[-8]^1])+original[-7:])]:
            p=root/(label.replace(' ','-')+'.gz');p.write_bytes(b);no(label,lambda p=p:ns['complete_gzip'](p))
        linked=root/'linked';os.link(control,linked);no('hardlink source rejected',lambda:ns['row'](control));linked.unlink()
        symlink=root/'alias';symlink.symlink_to(control);no('symlink source rejected',lambda:ns['row'](symlink))
        fifo=root/'fifo';os.mkfifo(fifo);no('special source rejected',lambda:ns['row'](fifo))
        env=root/'fixture.env';env.write_bytes(b'fictional');no('environment-suffix source rejected',lambda:ns['row'](env))
yes('complete conserved archive roundtrip over disposable bytes/directories/control',archive_test)
result={'schema':'persistent_string_promotion_generation4_preservation_independent_source_checks_v1','checks':checks,'check_count':len(checks),'all_passed':True,'checked_files':checked,'scope':'Source AST/recipe/history checks; exact retained terminal pure validation; corrupted fictional copies; unchanged archive body only on tiny owned temporary trees. Production main never invoked. Corrected fresh helper globals and owned-path guards prevent the original attempt01 scope violation; that incident is separately preserved and is not relabeled.','actual_preservation_job_started':False,'actual_build_payload_or_archive_read':False,'current_process_resource_or_lock_operation':False,'proof_acceptance':False,'full_port_complete':False}
with(HERE/'independent-source-results-attempt02.json').open('x')as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({k:v for k,v in result.items()if k not in ('checks','checked_files')},sort_keys=True))
