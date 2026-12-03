from pathlib import Path
import ast, difflib, hashlib, json, shutil, subprocess, sys

R=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port');N=R.parent/'.proof-native'
def sha(p):
    with Path(p).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def write(p,v):
    assert not p.exists();p.write_text(json.dumps(v,indent=2)+'\n')
packets=[Path('/tmp/x64-erec-alloc-source-proposal.json'),Path('/tmp/x64-dlp-copy-source-proposal.json'),Path('/tmp/x64-erec-alloc-copy-source-proposal.json')]
reviews=[Path('/tmp/x64-erec-alloc-root-source-review.json'),Path('/tmp/x64-dlp-copy-root-source-review.json'),Path('/tmp/x64-erec-alloc-copy-root-source-review.json')]
expected=['7e53908aa611a63f9e1aab6620ad717030c37cb2d428865f6a499249103e6b40','ef51f4b7ea291ae4c0d46ed572a3af11919009d6113e26eb4c5c7ebaa0201906','344b78b03805553036af5db3668afb858f0c28a693aaeec57945ee23db577a45']
modules=[];sources={};hashes={};direct={};generators={};originals={}
generated=N/'x64-erec-callees-generated';snapshot=N/'x64-erec-callees-proposed-sources';work=N/'x64-erec-callees-work'
for p in [generated,snapshot,work]:assert not p.exists()
for p in [generated,snapshot,work]:p.mkdir()
for packet,review,h in zip(packets,reviews,expected):
    assert sha(packet)==h
    s=json.loads(packet.read_text());assert json.loads(review.read_text())['proposal_sha256']==h
    for name in s['modules_in_dependency_order']:
        source=Path(s['sources'][name]);assert sha(source)==s['source_hashes'][name]
        assert sha(Path(s['snapshot'])/(name+'.v'))==sha(source)
        modules.append(name);hashes[name]=sha(source);direct[name]=s['direct_imports'][name]
        shutil.copyfile(source,snapshot/source.name)
        if name.startswith('AguaChecker'):
            shutil.copyfile(source,generated/source.name);sources[name]=str(generated/source.name)
        else:sources[name]=str(source)
        originals[str(source)]={'sha256':sha(source),'raw_text':source.read_text()}
    if 'generator' in s:
        gen=Path(s['generator']);assert sha(gen)==s['generator_sha256'];generators[str(gen)]=sha(gen)
        shutil.copyfile(gen,snapshot/gen.name)
        originals[str(gen)]={'sha256':sha(gen),'raw_text':gen.read_text()}
assert len(modules)==len(set(modules))==8
oldp=Path('/tmp/x64-install-selected-calls-native-firstcheck.py');assert sha(oldp)=='08c85beaa655986e7ac385709e58245aef05d7f14510bbfcebc2082728740068'
old=oldp.read_text();new=old
for suffix in ['work','generated','firstchecks']:
    new=new.replace('x64-install-selected-calls-'+suffix,'x64-erec-callees-'+suffix)
start=new.index('MODULES = ');end=new.index('\n',start);new=new[:start]+'MODULES = '+repr(modules)+new[end:]
of={n.name:n for n in ast.parse(old).body if isinstance(n,ast.FunctionDef)}
nf={n.name:n for n in ast.parse(new).body if isinstance(n,ast.FunctionDef)}
assert of.keys()==nf.keys()
assert all(ast.dump(of[n])==ast.dump(nf[n]) for n in of)
helper=Path('/tmp/x64-erec-callees-native-firstcheck.py');assert not helper.exists();helper.write_text(new)
diff=Path('/tmp/x64-erec-callees-firstcheck-driver.diff');assert not diff.exists();diff.write_text(''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile=str(oldp),tofile=str(helper))))
proposal=Path('/tmp/x64-erec-callees-native-firstcheck-proposal.json')
assert not proposal.exists()
result=subprocess.run([sys.executable,str(helper)],capture_output=True,text=True,cwd=R)
assert result.returncode==0,(result.returncode,result.stdout,result.stderr)
proposal.write_text(result.stdout);v=json.loads(result.stdout);assert v['source_hashes']==hashes
plan=Path('/tmp/x64-erec-callees-firstcheck-source-plan.json')
write(plan,{'status':'Eight fixed callee sources proposed for firstchecks only; no compiler launched',
    'modules':modules,'source_packets':{str(p):sha(p) for p in packets},'root_source_reviews':{str(p):sha(p) for p in reviews},
    'sources':sources,'source_hashes':hashes,'direct_imports':direct,'generators':generators,'originals':originals,
    'snapshot':str(snapshot),'generated_directory':str(generated),'work_directory':str(work),
    'helper':str(helper),'helper_sha256':sha(helper),'proposal':str(proposal),'proposal_sha256':sha(proposal),
    'predecessor_helper':str(oldp),'predecessor_helper_sha256':sha(oldp),'helper_diff':str(diff),'helper_diff_sha256':sha(diff),
    'deriver':str(Path(__file__)),'deriver_sha256':sha(Path(__file__)),
    'command':['python3',str(helper),'--compile',*modules],
    'prior_checkpoint':'verification/x64/checker-install-selection-checkpoint.json',
    'prior_checkpoint_sha256':'941c54611326c7fb3a3d2146a92e18106be0786ebc872d4f0658130cd7a709d6',
    'prior_saved_commit':'7a9fdf2364c50b4df590aaed2817669002ce6179',
    'resource_guards':v['guards'],'prelaunch_actual_free_kib':3355443,'additional_imports':0,
    'compilation_dependency_scope':'Exact accepted 5498 stores only; no dependency on the new dispatch cohort. Later cumulative audit must include that separately accepted cohort explicitly.',
    'scope':'Actual successful erec_alloc and recursive dlp_copy yield bounded reservation/top update, ordered low32 parameter writes and retention below the original top. Successful invocation and initialized pool-size premises remain explicit. Live-object freshness needs enclosing ownership; actual erec_ci extraction, header guards, env_push, full installation, compiler/ISA/native artifact and final recursive audit remain open.',
    'full_port_complete':False})
print('SOURCE_PLAN',sha(plan));print('HELPER',sha(helper));print('PROPOSAL',sha(proposal));print('DIFF',sha(diff))
