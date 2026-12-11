"""Independent static boundary confirmer review; no operational module execution."""
import ast,copy,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-final-boundary-review-root-launch-source-v6/retry-v2/confirm-static-v1'
O=E/'persistent-string-promotion-final-boundary-review-root-launch-v6';OLD=E/'persistent-string-promotion-final-boundary-review-root-launch-v5'
D=E/'persistent-string-promotion-final-boundary-review-source-v4';PRIOR=E/'persistent-string-promotion-final-boundary-review-source-v3'
HERE=E/'persistent-string-promotion-final-boundary-review-confirmer-independent-source-v6'
checked={};checks=[]
def check(name,value):assert value,name;checks.append(name)
def read(path,pin):
    raw=path.read_bytes();check('finite source pin '+str(path),hashlib.sha256(raw).hexdigest()==pin);checked[str(path)]=pin;return raw
def write(path,value):
    raw=(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
    with path.open('xb')as f:f.write(raw)
    return {'path':str(path),'sha256':hashlib.sha256(raw).hexdigest()}
manifest=json.loads(read(H/'manifest.json','af41ab60b02e113395c96997f87bba73b3dcffb5f83218efffe49875ddd8ffeb'))
freeze=json.loads(read(H/'freeze.json','4579e452e29375b08ab8959693dd678845452eb7977a7dee780838be31d1a074'))
check('closed frozen author source map has 14 entries',type(manifest['checked_files'])is dict and len(manifest['checked_files'])==14)
buffers={p:read(Path(p),pin)for p,pin in manifest['checked_files'].items()}
check('freeze binds exact author manifest',freeze['manifest']=={'path':str(H/'manifest.json'),'sha256':checked[str(H/'manifest.json')]})
check('author source and freeze make no runtime authority claim',all(v[k]is False for v in [manifest,freeze]for k in ['execution_authorization','proof_acceptance','full_port_complete'])and freeze['confirmation_executed']is False)
old=buffers[str(OLD/'confirm-boundary.py')];new=buffers[str(O/'confirm-boundary.py')]
check('independently pinned predecessor',hashlib.sha256(old).hexdigest()=='6914faa93bdc16ea38e598051be537a58c6663f4bbde9b5531ac7c70aeee10ec')
check('independently pinned candidate',hashlib.sha256(new).hexdigest()=='190e557617265527886b33d9cbb93a8a1cb075010fcb44828224a098209119c7')
changes={
 'persistent-string-promotion-final-boundary-review-source-v3':'persistent-string-promotion-final-boundary-review-source-v4',
 'persistent-string-promotion-final-boundary-review-root-launch-v5':'persistent-string-promotion-final-boundary-review-root-launch-v6',
 'persistent-string-promotion-final-boundary-review-v5':'persistent-string-promotion-final-boundary-review-v6',
 'persistent-string-promotion-final-boundary-review-root-capsule-v5.json':'persistent-string-promotion-final-boundary-review-root-capsule-v6.json',
 'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v5.json':'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v6.json',
 'f49d25be030981982a98265c47107474c3cf8e6001ebb02a122486aea3938f31':'3f98f44a22340dda3c3ba0eb4fb4b78561a8313939509e9bca1b95b595920589',
 '0e9e9f549f669518378c22a8852c9abe5bdf4e5d034221c0bcd37b9330f09be0':'89adcd7cfa22a17cfa11f446f4d1f7a11306f084b3e04a5d3de80d3eb4c7398c'}
# Independent literal-only reconstruction; do not call either author's generator.
expected=old
for a,b in changes.items():
    check('one exact old literal '+a,expected.count(repr(a).encode())==1)
    expected=expected.replace(repr(a).encode(),repr(b).encode())
check('independent reconstruction equals every candidate byte',expected==new)
restored=new
for a,b in changes.items():restored=restored.replace(repr(b).encode(),repr(a).encode())
check('inverse reconstruction equals every predecessor byte',restored==old)
oldtree=ast.parse(old);newtree=ast.parse(new)
class Delta(ast.NodeTransformer):
    def visit_Constant(self,node):
        if type(node.value)is str and node.value in changes:node.value=changes[node.value]
        return node
check('whole module AST differs only at seven exact constants',ast.dump(Delta().visit(copy.deepcopy(oldtree)),include_attributes=False)==ast.dump(newtree,include_attributes=False))
defs=lambda tree,text:{n.name:(ast.dump(n,include_attributes=False),ast.get_source_segment(text,n))for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
before=defs(oldtree,old.decode());after=defs(newtree,new.decode())
check('exact five helper definitions',set(before)==set(after)=={'raw','doc','ref','same','save'})
for name in before:check('unchanged helper bytes and AST '+name,before[name]==after[name])
for kind in [int,bool,type(None)]:check('all non-string constants unchanged '+kind.__name__,[n.value for n in ast.walk(oldtree)if isinstance(n,ast.Constant)and type(n.value)is kind]==[n.value for n in ast.walk(newtree)if isinstance(n,ast.Constant)and type(n.value)is kind])
cli=[n.value for n in ast.walk(newtree)if isinstance(n,ast.Constant)and type(n.value)is str and n.value.startswith('--')]
check('three actual hashes remain required CLI parameters',cli==['--collection-sha256','--outcome-sha256','--capsule-sha256'])
compile(new,'<candidate syntax only; never executed>','exec')
command=json.loads(buffers[str(D/'command-template.json')]);terminal=json.loads(buffers[str(D/'terminal-collection-contract.json')])
oldcommand=json.loads(read(PRIOR/'command-template.json','f49d25be030981982a98265c47107474c3cf8e6001ebb02a122486aea3938f31'))
oldterminal=json.loads(read(PRIOR/'terminal-collection-contract.json','0e9e9f549f669518378c22a8852c9abe5bdf4e5d034221c0bcd37b9330f09be0'))
driver=read(D/'review.py','60f531b28c5cc289828336c6e6ddda33f8d013b20803733918b4468a17779209')
validator=read(E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py','35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3')
argv=command['argv'];check('exact nine argv and only capsule digest null',len(argv)==9 and [i for i,x in enumerate(argv)if x is None]==[8])
check('exact driver source and duplicate digest',argv[5:8]==[str(D/'review.py'),checked[str(D/'review.py')],checked[str(D/'review.py')]])
check('same pinned interpreter switches and source loader',argv[:5]==oldcommand['argv'][:5])
normalized=copy.deepcopy(command);normalized['argv'][5:8]=oldcommand['argv'][5:8];normalized['capsule_path']=oldcommand['capsule_path']
check('only source argv and capsule path change in command template',normalized==oldcommand)
normalized=copy.deepcopy(terminal)
for key in ['collection_path','outcome_path']:normalized[key]=oldterminal[key]
check('only collection and outcome paths change in terminal contract',normalized==oldterminal)
check('exact fresh capsule path',command['capsule_path']==str(C/'persistent-string-promotion-final-boundary-review-root-capsule-v6.json'))
check('exact fresh collection and outcome paths',terminal['collection_path']==str(O/'tool-terminal-collection.json')and terminal['outcome_path']==str(E/'persistent-string-promotion-final-boundary-review-v6/outcome.json'))
check('strict timed poll wrapper shape',terminal['poll_fields']==['tool','arguments','tool_result','recorded_utc'])
check('strict validator exact path and hash',terminal['unchanged_post_validator']=={'path':str(E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py'),'sha256':'35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3'})
check('templates remain unissued and unauthorizing',all(command[k]is None for k in ['actual_command_request','actual_root_capsule','actual_tool_terminal_collection'])and all(v[k]is False for v in [command,terminal]for k in ['execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete']))
text=new.decode()
important={
 'full terminal validation':"ns['validate_collection'](adapted,argv,outcome)",
 'all retained polls compared':"for n,poll in enumerate(collection['collections'],1):assert same(poll,doc(O/('poll-%03d.json'%n)))",
 'actual command request compared':"assert same(collection['start']['arguments'],doc(O/'command-request.json')['arguments'])",
 'closed complete observation maps':"assert set(physical['leaf_identities'])==set(physical['first_reads'])==set(physical['second_reads'])==set(pins)",
 'four physical leaf identities compared':"for k in ('before_identity','opened_identity','after_fd_identity','after_identity'):assert same(row[k],identity)",
 'both ancestor maps compared':"for k in ('parents_before','parents_after'):assert same(row[k],expected_parents)",
 'exact census and byte totals':"assert total==physical['total_bytes']==result['complete_checked_bytes']==expected_bytes and result['complete_checked_file_count']==expected_count",
 'prepared leader control sessions preserved':"for k in ('leaders','required_absent_pids','post_disposition_sessions'):assert same(result[k],prepared[k])",
 'complete chronology retained':"assert all(ns['utc'](a)<=ns['utc'](b)for a,b in zip(times,times[1:]))",
 'exclusive metadata writes':"p.open('xb').write(b)",
 'unchanged metadata read cap':"assert p.stat().st_size<=64*2**20",
 'unchanged leaf cap and single-link restriction':"identity['nlink']==1 and type(identity['size'])is int and identity['size']<=256*2**20"}
for label,literal in important.items():check('preserved '+label,literal in text and literal in old.decode())
check('current source cannot accept without three supplied actual hashes',sum(isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute)and n.func.attr=='add_argument'and any(k.arg=='required'and isinstance(k.value,ast.Constant)and k.value.value is True for k in n.keywords)for n in ast.walk(newtree))==3)
# Negative reconstruction checks detect an extra cap change and an unrelated path change.
for label,mutant in [('changed physical read cap',new.replace(b'64*2**20',b'128*2**20',1)),('wrong current capsule path',new.replace(b'root-capsule-v6.json',b'root-capsule-v5.json',1))]:check('independent reconstruction rejects '+label,mutant!=expected)
checked[str(Path(__file__))]=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
review={'schema':'persistent_string_promotion_boundary_confirmer_v6_independent_source_review_v1','scope':'Independent static review of the frozen boundary confirmer and its exact source/contract delta. Reviewer authored neither confirmer nor generator. No runtime or actual boundary acceptance is reviewed.','source_review_passed':True,'blocking_findings':[],'source':manifest['source'],'author_manifest':{'path':str(H/'manifest.json'),'sha256':checked[str(H/'manifest.json')]},'author_freeze':{'path':str(H/'freeze.json'),'sha256':checked[str(H/'freeze.json')]},'checked_files':dict(sorted(checked.items())),'checks':checks,'checks_count':len(checks),'all_five_helper_definitions_byte_identical':True,'independent_whole_file_reconstruction_exact':True,'seven_literal_changes_only':True,'actual_confirmer_or_generator_executed':False,'actual_runtime_payload_or_process_reads':False,'actual_boundary_accepted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
result=write(HERE/'review.json',review);print(json.dumps({'review':result,'checks':len(checks),'checked_files':len(checked),'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
