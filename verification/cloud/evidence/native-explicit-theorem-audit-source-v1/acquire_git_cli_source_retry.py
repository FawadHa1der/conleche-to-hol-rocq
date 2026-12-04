"""Root-authorized exact public commit acquisition; no checkout or upstream execution."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

OUT=Path(__file__).resolve().parent;C=OUT.parents[1]
COMMIT='c260aee449e6bda694d253413ba713249803b4cb'
URL='https://github.com/leanprover/lean4.git'
def sha(b):return hashlib.sha256(b).hexdigest()
def gitid(kind,b):return hashlib.sha1(kind.encode()+b' '+str(len(b)).encode()+b'\0'+b).hexdigest()
def write(p,v):
    with p.open('x')as f:json.dump(v,f,indent=2,sort_keys=True);f.write('\n')
planpath=C/'native-extra-tools-plan-v1.json';planraw=planpath.read_bytes();plan=json.loads(planraw)
assert any(x['repository']=='leanprover/lean4'and x['url'].startswith('https://github.com/leanprover/lean4/')for x in plan['extra_lean_archives'])
receiptpath=C/'evidence/native-toolchain-v1/install-20261203T230454Z-ud4m4adg/receipt.json';receiptraw=receiptpath.read_bytes()
assert next(p for p in json.loads(receiptraw)['pins']if p['key']=='conagua')['lean_commit']==COMMIT
base=Path(tempfile.mkdtemp(prefix='native-audit-cli-source-',dir='/tmp'));base.chmod(0o700)
repo=base/'checkout.git';hooks=base/'empty-hooks';hooks.mkdir()
env={'PATH':'/usr/bin:/bin','LC_ALL':'C','TZ':'UTC','GIT_CONFIG_NOSYSTEM':'1',
 'GIT_CONFIG_SYSTEM':'/dev/null','GIT_CONFIG_GLOBAL':'/dev/null',
 'GIT_TERMINAL_PROMPT':'0','GIT_ASKPASS':'/bin/false','SSH_ASKPASS':'/bin/false',
 'GIT_NO_REPLACE_OBJECTS':'1','GIT_PROTOCOL_FROM_USER':'0'}
network_names=['HTTPS_PROXY','HTTP_PROXY','ALL_PROXY','NO_PROXY','https_proxy','http_proxy','all_proxy','no_proxy','SSL_CERT_FILE','SSL_CERT_DIR','CURL_CA_BUNDLE','GIT_SSL_CAINFO','GIT_SSL_CAPATH','REQUESTS_CA_BUNDLE']
network={k:os.environ[k]for k in network_names if os.environ.get(k)}
env.update(network)
def safe_error(raw):
    result=raw.decode(errors='replace')
    for value in network.values():result=result.replace(value,'[managed-network-context]')
    return result
prefix=['/usr/bin/git','-c','credential.helper=','-c','core.hooksPath='+str(hooks),
 '-c','protocol.allow=never','-c','protocol.https.allow=always','-c','gc.auto=0',
 '-c','maintenance.auto=false']
calls=[]
def run(args,limit=300):
    p=subprocess.run(prefix+args,env=env,cwd=base,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=limit)
    calls.append({'argv':prefix+args,'returncode':p.returncode,'stdout_sha256':sha(p.stdout),
      'stderr':safe_error(p.stderr)})
    if p.returncode:raise RuntimeError('source Git command failed: '+str(args)+': '+safe_error(p.stderr))
    return p.stdout
try:
    run(['init','--bare','--template=',str(repo)])
    common=['--git-dir='+str(repo)]
    run(common+['remote','add','origin',URL])
    run(common+['config','remote.origin.promisor','true'])
    run(common+['config','remote.origin.partialclonefilter','blob:none'])
    run(common+['fetch','--no-tags','--depth=1','--filter=blob:none','origin',COMMIT])
    assert run(common+['rev-parse','FETCH_HEAD']).decode().strip()==COMMIT
    commit=run(common+['cat-file','commit',COMMIT]);assert gitid('commit',commit)==COMMIT
    with (OUT/'git-selected-commit.txt').open('xb')as f:f.write(commit)
    tree=commit.splitlines()[0].decode().split();assert tree[0]=='tree';root_tree=tree[1]
    tree_evidence=[];oid=root_tree
    parts=['src','shell','lean.cpp']
    for index,name in enumerate(parts):
        raw=run(common+['cat-file','tree',oid]);assert gitid('tree',raw)==oid
        entries=[];pos=0
        while pos<len(raw):
            end=raw.index(b'\0',pos);header=raw[pos:end].decode();mode,entry=header.split(' ',1);child=raw[end+1:end+21].hex();entries.append({'mode':mode,'name':entry,'oid':child});pos=end+21
        row=next(x for x in entries if x['name']==name)
        assert row['mode']==('100644'if index==len(parts)-1 else'40000')
        tree_evidence.append({'oid':oid,'raw_hex':raw.hex(),'selected_entry':row})
        oid=row['oid']
    blob=run(common+['cat-file','blob',oid]);assert gitid('blob',blob)==oid
    target=OUT/'selected-git/src/shell/lean.cpp';target.parent.mkdir(parents=True)
    with target.open('xb')as f:f.write(blob)
    assert target.read_bytes()==blob and target.stat().st_nlink==1 and not target.is_symlink()
    assert not(repo/'objects/info/alternates').exists()and not(repo/'commondir').exists()
    assert planpath.read_bytes()==planraw and receiptpath.read_bytes()==receiptraw
    write(OUT/'git-cli-source-acquisition-v2.json',{'schema':'native_explicit_audit_git_cli_source_acquisition_v1',
     'status':'exact_commit_tree_blob_plain_snapshot_verified','repository':URL,'commit':COMMIT,
     'commit_raw_sha256':sha(commit),'root_tree':root_tree,'tree_chain':tree_evidence,
     'file':{'git_path':'src/shell/lean.cpp','git_blob':oid,'sha256':sha(blob),'bytes':len(blob),'snapshot':str(target)},
     'private_bare_repository':str(repo),'no_checkout':True,'no_alternates_or_common_dir':True,
     'empty_hooks':str(hooks),'fixed_environment':{k:v for k,v in env.items()if k not in network},'managed_network_variable_names':sorted(network),'network_context_values_recorded':False,'commands':calls,
     'retained_origin_authority':{'path':str(planpath),'sha256':sha(planraw)},
     'retained_commit_authority':{'path':str(receiptpath),'sha256':sha(receiptraw)},
     'upstream_code_executed':False,'current_native_provider_authenticated':False,
     'proof_acceptance':False,'full_port_complete':False})
    print(json.dumps({'path':str(target),'git_blob':oid,'bytes':len(blob),'sha256':sha(blob)}))
except BaseException as error:
    write(OUT/'git-cli-source-acquisition-failure-v2.json',{'status':'source_acquisition_failed_no_fallback','error':str(error),'repository':URL,'commit':COMMIT,'private_bare_repository':str(repo),'commands':calls,'proof_acceptance':False,'full_port_complete':False})
    raise
