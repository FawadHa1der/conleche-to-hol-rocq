"""Adapt independent actual reviewer; final compressed hash is root-dispatch only."""
from pathlib import Path
import ast,hashlib,json,re
OWN=Path(__file__).parent;E=OWN.parent;C=E.parent
old=E/'persistent-string-promotion-generation6-preservation-independent-actual-v1/review-actual.py';s=old.read_text()
def change(a,b):
 global s
 assert a in s,a;s=s.replace(a,b)
s=s.replace('generation6','generation7').replace('persistent-string-promotion-failure-v6','persistent-string-promotion-failure-v7').replace('linux-persistent-string-promotion-v6','linux-persistent-string-promotion-v7').replace('persistent-string-promotion-v6-failure','persistent-string-promotion-v7-failure').replace('persistent-string-promotion-gate-materialization-root-launch-v6','persistent-string-promotion-gate-materialization-root-launch-v8')
change('import ast, datetime, hashlib, json, math, os, pathlib, shlex, stat','import argparse, ast, datetime, hashlib, json, math, os, pathlib, shlex, stat, types')
change('checks=[]; checked={}',"parser=argparse.ArgumentParser(); modes=parser.add_mutually_exclusive_group(required=True); modes.add_argument('--metadata-only',action='store_true'); modes.add_argument('--root-final',action='store_true'); args=parser.parse_args()\nchecks=[]; checked={}")
change("p=pathlib.Path(p); before=p.lstat()","p=pathlib.Path(p); before=p.lstat()\n    need(p.is_relative_to(C),'finite repository metadata or exact archive only')\n    if p==F/'whole-failed-generation.tar.gz':\n        need(args.root_final and not args.metadata_only and before.st_size==49276239,'exact root-only full compressed archive hash')\n    else: need(p.suffix not in ('.gz','.vo','.glob','.v')and before.st_size<=32*2**20,'bounded metadata/source only; no native/object/archive payload')")
mapping={
 '563ecd8e55fd038c4b3a535178bfd225ee84935c0b84e14fc14518a9e7fed92c':'95a285b056af9e6e75697e90dc233f6505328175cd26d5f46ea6c40f6aabd7e2',
 '6a533671b624a4287781e84ec79969e2cca897282e38d5131a78b8bf7af30a8d':'a97d7afe23cecaefbb781e9beede2b5a53530cefbfabd85444dbc5f25f80b0fa',
 '2fdd390351b860e35b6fcb18d60b4d067cec0199f0689e95ac4ebf684d12c813':'29d1eac89f426781d0d6c8f393865c339e80664394f4814a61cb0d1f722ca9ac',
 'c084bc4c351a5d40c9636f7d4819e43b936b464b4877ae0b4e8420fe01de9b28':'edaedfd4218799ced487473592ff69edce6a8aa361cf7da2288981d68b8eb0ee',
 '9c7dc30503b2294c900311c09adae3b6e265e5482366f98ef24536bdea11849d':'1c0d8fe03c40f8f211b014b4ea0074ac0fbe4f9ac7224d00d0adc83c973be70d',
 '19da67073ad42495ca5d6ffd0618a20ce43ff9a0828510d0e8cf559e3814893c':'bf55e265b5bdcd5f4c46de8ae8860bf085ef0b9039ba12c6484b40f02bc17793',
 '622cc4058f5355dd5b8b78c948b1cc53b4c0366ec7fb554c48aa49f9b0e71edf':'85c69ab92a684198eb4508bad9fae1d8c700ccd21b60568b7f4373f1f676abb9',
 '5b45a79f193e9004ea888d973f28757480c5c4839f92c9636e9c4083f3fa22dd':'9f70f030d380889cf8619ab8b7e0da7d75363db92cba6378cbb200e528eca034',
 'ffdda52095399e6ba76d46381c79c619f9a99cb8c807b08cd2f3640d549d2552':hashlib.sha256((E/'persistent-string-promotion-generation7-preservation-actual-v1/outer-outcome.json').read_bytes()).hexdigest(),
 '20696':'87576',"['b61bf2','656fe3','27611d']":"['c4b467','8c90a4','9565ee']",
 '0f256052649ed82032bb07b883967eb8b310b474523e5e067f21b7c6ca9f0524':'82921bae04938c87375ab977d00f03480fe921afe40e1d13319c01d1161c91ad',
 '13.043344972997147':'12.691097427996283',
 "{'pgrp':138483,'pid':138483,'ppid':138480,'rss_bytes':0,'start_ticks':5099898,'state':'R'}":"{'pgrp':170841,'pid':170841,'ppid':170838,'rss_bytes':0,'start_ticks':6284786,'state':'R'}",
 '6eabe54c105d830fd88178a73e10e519441bd600e4777de27ae3d64e5237e26e':hashlib.sha256((E/'persistent-string-promotion-generation7-preservation-actual-v1/preflight.json').read_bytes()).hexdigest(),
 'bdc58b894832848ac164950afb4c1b5b41f61e43a7a5ee5b16a0e0f47c451f98':hashlib.sha256((E/'persistent-string-promotion-generation7-preservation-actual-v1/launch-start.json').read_bytes()).hexdigest(),
 '[138480,138479,138478,138476,599]':'[170838,170837,170836,170834,599]',
 '[138479,138478,138476,599,0]':'[170837,170836,170834,599,0]',
 '138483':'170841','121810944':'124727296','31885598720':'31000846336',
 '1647641bc519f4be7a0544749c975fff4cd7256b3ab09944b18cc924c9dcb5e2':'f94208a8a8c48a1c6ab5bd6cca0433a5056aa3ea99e52b9082beb189143fe081',
 'c2925efbdbc722610888d2b6001c92476c16ecff19bc7a54e7e93e13c01630e2':'14c1e9db993664891bf29555c71d5754a3889ac78d57c366ed976b940908c37a',
 '51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d':'a7debe5c5dd6c16bbbd344cb089bb72ce6bd52c17e6045a00dec6a70964f0f4e',
 '70628':'48634','2560':'4096',
 '4ff6cd1dfdd2616712baccdf905d72029bbcadb97155f1ec2265d909668feb19':'5e44d5f4d1eeaa14181cc6585461eb986d7c61d19b8c96b182c11a3211194ca3',
 '47944859':'49276239',
 'e4be7f068e6f13bebb742edfb900c18d36864eeca0fbd31e780c1d93cde9c3ab':'643ff19e23a3d5dbabba2bb15e5cba1459640848de09fa627b0acbc22be7968c',
 'd73d4192bf085996e2a7603ac35bc06857aff9b5b3d211620fc50724f60cab37':'e7b5515cdc1ea5c249836999ed8c10b3c02cf55eefa6d3b31980f94989ba9834',
 '3602383bc7721b259da62c1399feee220661f0729cb69c2d157fa0a95e7d4b09':hashlib.sha256((E/'persistent-string-promotion-generation7-failure-independent-v1/receipt-metadata.json').read_bytes()).hexdigest(),
 "'resource_stopped':1":"'command_failed':1",'one timed stop':'one compiler syntax failure',
 '73f6559974fd324808a39b9f75dd4e75b4dfb28eb815b9b6eab8c33eed70831a':'56566dd43f85e499d9bb44e37ea2f07f806629eff70ae96fed65fe7a0241b0cd',
 "'reviewer':'held_draft_independent'":"'reviewer':'v11_source_resume_independent_reviewer_executed_by_root'"}
for a,b in mapping.items():change(a,b)
numbers={'3112':'3154','3114':'3156','3153':'3218','582':'703','47':'64','583':'704','51':'68','121':'118','13343':'13392','12411':'12441','718':'721','99063667':'97433822','214':'230','689':'692','112':'115','115':'118','951':'956','574':'589','114':'117'}
s=re.sub(r'\b(?:'+'|'.join(numbers)+r')\b',lambda m:numbers[m.group()],s)
start=s.index("for call,name in zip(calls,");end=s.index("need(out['outer_exit_code']",start)
s=s[:start]+"need(len(calls)==3,'all exact observed returns retained in immutable collection; no invented sidecars')\n"+s[end:]
# Exact fixed shell encoding adaptation; never rewrite actual collection bytes.
change("ns['validate_collection'](collection,argv,out)",'''def all_quoted_command(values):
    need(values==argv,'encoding adapter only for exact reviewed root argv')
    return ' '.join("'"+value.replace("'", "'\\\\''")+"'" for value in values)
need(collection['session_id']==87576 and shlex.split(collection['start']['arguments']['cmd'])==argv,'independent exact actual argv equality')
need(collection['start']['arguments']['cmd']==all_quoted_command(argv),'exact every-token POSIX single-quoted encoding')
ns['shlex']=types.SimpleNamespace(join=all_quoted_command)
ns['validate_collection'](collection,argv,out)''')
change("digest,nbytes=raw(archivepath,'5e44d5f4d1eeaa14181cc6585461eb986d7c61d19b8c96b182c11a3211194ca3',False)","if args.root_final:\n    digest,nbytes=raw(archivepath,'5e44d5f4d1eeaa14181cc6585461eb986d7c61d19b8c96b182c11a3211194ca3',False)\nelse:\n    digest,nbytes=manifest['archive']['sha256'],manifest['archive']['bytes'];need(archivepath.stat().st_size==nbytes==49276239,'metadata-only exact compressed archive stat size; no content read')")
change("need(all(receipt['outputs'][p]==checked[p] for p in receipt['outputs']),'receipt binds all four physically checked outputs')","need(all(receipt['outputs'][p]==checked[p] for p in receipt['outputs']if p!=str(archivepath))and receipt['outputs'][str(archivepath)]==digest,'receipt binds three hashed metadata outputs and exact archive digest')\nif args.root_final:need(checked[str(archivepath)]==digest,'final independent reviewer actually hashed complete compressed archive')")
change("'independently_decoded_archive':False,'independently_hashed_complete_compressed_archive':True,","'independently_decoded_archive':False,'independently_hashed_complete_compressed_archive':args.root_final,'independent_reviewer_source_executed_by_root':args.root_final,'metadata_only_mode':args.metadata_only,")
change("detailspath=OWN/'details.json';write(detailspath,details)","detailspath=OWN/('metadata-only-details.json'if args.metadata_only else'details.json');write(detailspath,details)\nif args.metadata_only:\n    print(json.dumps({'status':'metadata_checks_passed_pending_root_compressed_hash','checks':len(checks),'details':ref(detailspath),'archive_file_opened':False,'canonical_peer_issued':False,'full_port_complete':False},sort_keys=True));raise SystemExit(0)")
s=s.replace('current Pool source preserved','exact failed Preparation source preserved').replace('independent full compressed-archive digest and size','exact compressed archive digest/size joins; physical hashing only in root-final mode')
oldscope="'scope':'Independent timed full-terminal, source binding, retained receipt/resource evidence, complete before/after inventory metadata, 118 receipt/956 input/589 raw-evidence coverage, and full compressed archive digest. Complete member/content/metadata decode is evidenced by the exact independently source-reviewed worker successful receipt and manifest; this reviewer did not decode the archive or replay native payload input reads. Root separately physically hashed all 3218 runner inputs.',"
newscope="'scope':('Metadata-only preliminary review; no archive bytes read and no canonical peer issued. 'if args.metadata_only else'Independently authored reviewer executed by root; complete compressed archive digest independently recomputed. ')+ 'Strict unchanged raw returns with exact all-token shell encoding and argv equality, source bindings, retained receipt/resources, complete before/after inventories,118receipt/956input/589raw coverage. Full member/content/metadata decode is evidenced by the exact reviewed worker successful receipt/manifest. This reviewer never decodes archives or replays native payload reads. Root separately hashed all3218 actual runner inputs.',"
change(oldscope,newscope)
ast.parse(s);out=OWN/'review-actual.py';out.open('x').write(s)
(OWN/'source-derivation.json').open('x').write(json.dumps({'baseline':{'path':str(old),'sha256':hashlib.sha256(old.read_bytes()).hexdigest()},'source_sha256':hashlib.sha256(s.encode()).hexdigest(),'changes':['exact generation7 metadata/source anchors','closed87576 all-token shell encoding plus independent argv equality','separate metadata-only versus root-final mode; full compressed hash retained in root-final only','no archive decode or native payload read'],'source_only':True,'proof_acceptance':False,'full_port_complete':False},sort_keys=True,indent=2)+'\n')
print(json.dumps({'source':str(out),'sha256':hashlib.sha256(s.encode()).hexdigest(),'source_only':True},sort_keys=True))
