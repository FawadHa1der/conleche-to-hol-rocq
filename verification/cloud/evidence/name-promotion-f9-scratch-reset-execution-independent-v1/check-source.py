"""Independent finite source checks and Python-transcription fixtures; never Rocq execution."""
from pathlib import Path
import copy,hashlib,json,re,sys
ROOT=Path('/workspace/conleche-to-hol-rocq');C=ROOT/'verification/cloud';E=C/'evidence'
AUTHOR=E/'name-promotion-f9-scratch-reset-source-v1';OUT=E/'name-promotion-f9-scratch-reset-execution-independent-v1'
FIXED={
 str(C/'name-promotion-f9-scratch-reset-execution-source-v1.json'):'24615f572647f76988d55b4470eda46801357bcd49c306185bcb540a2a50dede',
 str(AUTHOR/'manifest.json'):'2f105b3f7973e580ea947f95e9ba40c28f4e62acb13f7605ae341d031fbf252e',
 str(AUTHOR/'freeze.json'):'6e525468b6a960b6682c00ebe192fcc1a6d28563d16b2162b0a1b968486370a2',
 str(E/'name-promotion-f9-scratch-reset-execution-source-terminal-v1.json'):'b73c4be94a3f5f546492092cf02e180b4725c6092da83de2b10dfbdcf5703ef6',
 str(C/'name-promotion-f9-scratch-reset-root-design-review-v1.json'):'66bd7bb6ceb74c3c06b1c74fe40dcb41ae312811372d299be6fa6d425e074574'}
files={};checks=[];anchors=[]
def read(path,digest=None,size=None):
    p=Path(path);assert p.is_relative_to(ROOT)and p.resolve()==p
    raw=p.read_bytes();sha=hashlib.sha256(raw).hexdigest()
    assert digest is None or digest==sha
    assert size is None or size==len(raw)
    files[str(p.relative_to(ROOT))]={'sha256':sha,'bytes':len(raw)}
    return raw
fixed={p:json.loads(read(p,d))for p,d in FIXED.items()}
manifest=fixed[str(AUTHOR/'manifest.json')]
for path,item in manifest['files'].items():read(ROOT/path,item['sha256'],item['bytes'])
pins=json.loads(read(AUTHOR/'input-pins.json'))
for path,item in pins['files'].items():read(ROOT/path,item['sha256'],item['bytes'])
assert len(manifest['files'])==17 and len(pins['files'])==117
allowed={str(ROOT/p)for p in files}|{str(Path(__file__))}
outputs={str(OUT/n)for n in('checks.json','reviewed-input-pins.json','source-anchors.json')}
def audit(event,args):
    if event=='open':
        assert isinstance(args[0],str)and args[0]in allowed|outputs,('finite source access',args[0])
    if event.startswith(('subprocess.','socket.'))or event in('os.system','os.fork','os.posix_spawn','os.exec'):
        raise RuntimeError('source-only process/network refusal')
sys.addaudithook(audit)
def check(label,value):
    assert value,label;checks.append({'check':label,'passed':True})
def clean(source):
    out=[];depth=0;i=0
    while i<len(source):
        if source[i:i+2]=='(*':depth+=1;i+=2;continue
        if depth and source[i:i+2]=='*)':depth-=1;i+=2;continue
        if depth:out.append('\n'if source[i]=='\n'else' ')
        else:out.append(source[i])
        i+=1
    assert depth==0
    return ''.join(out)
def body(source,name):
    match=re.search(r'\b(?:Definition|Fixpoint|Lemma|Theorem)\s+'+re.escape(name)+r'\b',source);assert match,name
    stop=re.search(r'\n(?:Definition|Fixpoint|Lemma|Theorem|End |Print Assumptions)',source[match.end():])
    end=len(source)if stop is None else match.end()+stop.start()
    return source[match.start():end]
targets=['Code','Memory','Vacate','Frame','Tail','Invoke','Epoch']
sources={part:read(ROOT/('rocq/AguaLArenaScratchReset'+part+'.v')).decode()for part in targets}
check('seven modules no admitted axioms or parameters',all(not re.search(r'\b(?:Admitted|Axiom|Axioms|Parameter|Parameters|admit|Abort)\b',clean(s))for s in sources.values()))
check('35 closed source proof scripts',sum(len(re.findall(r'\bProof\.',clean(s)))for s in sources.values())==35 and sum(len(re.findall(r'\bQed\.',clean(s)))for s in sources.values())==35)
for part,source in sources.items():
    for match in re.finditer(r'\b(?:Definition|Fixpoint|Lemma|Theorem)\s+(\w+)',clean(source)):
        start=source.count('\n',0,match.start())+1
        anchors.append({'path':'rocq/AguaLArenaScratchReset'+part+'.v','declaration':match.group(1),'line':start,
                        'source_sha256':files['rocq/AguaLArenaScratchReset'+part+'.v']['sha256']})
code=sources['Code'];slots=[int(n)for n in re.search(r'\[([^]]+)\]',body(code,'scratchSlots')).group(1).replace('%nat','').split(';')]
counts=[int(n)for n in re.search(r'\[([^]]+)\]',body(code,'scratchCounts')).group(1).split(';')]
uproot=E/'native-explicit-header-census-v1/sources/conagua/ConAgua'
scratch=read(uproot/'Arena/Scratch.lean').decode();layout=read(uproot/'Layout.lean').decode()
upnames=[n.strip()for n in re.search(r'def scrSlots.*?\[([^]]+)\]',scratch,re.S).group(1).split(',')]
upcounts=[int(n.strip())for n in re.search(r'def scratchCnts.*?\[([^]]+)\]',scratch,re.S).group(1).split(',')]
bindings={n:int(re.search(r'Arena\.'+n+r'\s*:\s*word[^\n]*:=\s*([0-9]+)',layout).group(1))for n in upnames}
check('exact19 upstream slot IDs/order distinct',len(slots)==len(set(slots))==19 and slots==[bindings[n]for n in upnames])
check('exact19 upstream count addresses/order distinct',len(counts)==len(set(counts))==19 and counts==upcounts)
check('CTL1 PT062 fixed layout IDs',bool(re.search(r'Arena\.CTL[^\n]*:= 1\b',layout))and bool(re.search(r'Arena\.PT0[^\n]*:= 62\b',layout)))
check('literal function one parameter sixteen locals',':= FunDecl 1 16 (Seq scratchHead scratchTail).'in code)
check('literal successor mapping covers all blocks',':= mapS Datatypes.S (scratchVacS scratchSlots).'in code)
check('wrap retained and head zero precedes tail increment',all(s in code for s in('Compare Ule (Const scratchLimit) (Var 1)','Seq scratchVac (St64 1 (Const (W 62)) (Const (W 0)))','Binary BAdd (Var 1) (Const scratchEpochStep)')))
check('literal SCB limit step and scratch pool base',all(str(n)in code for n in(2**62,2**32,2**40)))
check('PT0 conditional save and saved-top read remain literal',all(s in code for s in('Binary BShr (Var 2) (Const (W 40))','St64 62 (Const (W 0)) (Var 2)','Ld64 62 (Const (W 0))')))
for name in ('scratch_reset_success','scratch_reset_zero_state_frame'):
    header=body(sources['Invoke'],name).split('Proof.')[0]
    check(name+' has exactly lookup/success premises',header.count('->')==2 and 'lookup p "scratch_reset"=Some exactScratchReset' in header and 'invoke p(exec p fuel)"scratch_reset"'in header)
check('public execution statements add no layout capacity or post callbacks',all(term not in clean(sources['Invoke']).split('Theorem scratch_reset_success')[1]for term in('TierLayout','NameStores','PoolOK','NWFAt','PNContext','forall post')))
check('CTL62 bound derived from successful load',all(s in body(sources['Invoke'],'scratch_head_success')for s in('ld64(heap s)(tier0 1)(W 62)','ld64_bound Base','bound(W 62)(words(heap s)(tier0 1))=true')))
check('no initial NameStores or layout facts for other16',all(not re.search(r'\b(?:TierLayout|NameStores|NWFAt|PoolOK|PNContext)\b',clean(s))for s in sources.values()))
check('full frame tracks lengths bytes globals external arrays',all(s in body(sources['Frame'],'ScratchFrame')for s in('List.length','bytes t a=bytes m a','globals t g=globals m g','a<>tier0 1','a<>tier0 62','In sa scratchSlots')))
check('epoch uses derived room with both ordinary/wrap formula',all(s in sources['Epoch']for s in('scratch_pre_ctl_bound','scratch_vac_ctl','then scratchEpochStep','else add(readWord m(tier0 1)(W 62))scratchEpochStep','as[Values[Final Inside]]','rewrite scratch_reset_epoch by exact Inside')))
plan=json.loads(read(AUTHOR/'dependencies.json'));modules=plan['modules']
check('closure60 targets7 order unique',len(modules)==plan['module_count']==60 and len(plan['targets'])==7 and len(plan['order'])==len(set(plan['order']))==60)
edges=0
for name,item in modules.items():
    source=clean(read(ROOT/item['path'],item['sha256']).decode())
    imports=sorted(set(token for block in re.findall(r'From\s+ConLeche\s+Require\s+(?:Import|Export)\s+([^.]+)\.',source,re.S)for token in block.split()))
    check('exact lexical dependencies '+name,imports==sorted(item['imports'])and all(dep in modules for dep in imports))
    check('dependency order '+name,all(plan['order'].index(dep)<plan['order'].index(name)for dep in imports))
    edges+=len(imports)
check('closure358 lexical edges',edges==358)
ren=lambda x:{0:1,1:0,7:8,8:9,9:7}.get(x,x)
inv=lambda x:{0:1,1:0,7:9,8:7,9:8}.get(x,x)
check('finite renaming inverse0..255',all(inv(ren(i))==i for i in range(256)))
check('used locals0/7/8 map to successor',all(ren(i)==i+1 for i in(0,7,8))and ren(1)==0)
check('renaming source theorem orientation retained',all(s in sources['Vacate']for s in('as [source [Source [Heap Locals]]]','rewrite Heap; exact Memory.','specialize (Locals 1%nat)','rewrite Locals; exact ParamFrame.')))

# Independent Python transcription: useful finite fixtures, not execution of Rocq/Lean.
MOD=2**64;LIMIT=2**62;STEP=2**32;BASE=2**40
def rd(m,a,i):return m.get(a,[])[i]if 0<=i<len(m.get(a,[]))else 0
def st(m,a,i,v):
    result=copy.deepcopy(m)
    if 0<=i<len(result.get(a,[])):result[a][i]=v%MOD
    return result
def checked_rd(m,a,i):
    if not 0<=i<len(m.get(a,[])):raise ValueError('bounds')
    return m[a][i]
def checked_st(m,a,i,v):checked_rd(m,a,i);return st(m,a,i,v)
def model(m,f):
    m=copy.deepcopy(m)
    if rd(m,(1,0),62)>=LIMIT:
        for sa in slots:
            a=(sa,1);cursor=(rd(m,a,1)+2)%MOD;n=((rd(m,a,0)+8)%MOD)>>2
            assert n<=3,'finite fixture only'
            for _ in range(n):
                for off in range(8):m=st(m,a,(cursor+off)%MOD,0)
                cursor=(cursor+8)%MOD
        m=st(m,(1,0),62,0)
    m=st(m,(1,0),62,rd(m,(1,0),62)+STEP);m=st(m,(1,0),1,f)
    for address in counts:m=st(m,(1,0),address,0)
    top=rd(m,(1,0),0)
    if top>>40==0:m=st(m,(62,0),0,top)
    return st(m,(1,0),0,BASE if f else rd(m,(62,0),0))
def execute(m,f,fuel):
    if fuel==0:raise ValueError('fuel')
    m=copy.deepcopy(m);base=checked_rd(m,(1,0),62)
    if base>=LIMIT:
        for sa in slots:
            a=(sa,1);cursor=(checked_rd(m,a,1)+2)%MOD;count=((checked_rd(m,a,0)+8)%MOD)>>2;remaining=fuel
            while True:
                if remaining==0:raise ValueError('fuel')
                if count==0:break
                for off in range(8):m=checked_st(m,a,(cursor+off)%MOD,0)
                cursor=(cursor+8)%MOD;count=(count-1)%MOD;remaining-=1
        m=checked_st(m,(1,0),62,0)
    base=checked_rd(m,(1,0),62);m=checked_st(m,(1,0),62,base+STEP);m=checked_st(m,(1,0),1,f)
    for address in counts:m=checked_st(m,(1,0),address,0)
    top=checked_rd(m,(1,0),0)
    if top>>40==0:m=checked_st(m,(62,0),0,top)
    return checked_st(m,(1,0),0,BASE if f else checked_rd(m,(62,0),0))
def memory(base,top,header=0,offset=0):
    m={(1,0):[101]*63,(62,0):[77],(999,0):[7,8,9]};m[(1,0)][62]=base;m[(1,0)][0]=top
    for sa in slots:m[(sa,1)]=[header,offset]+[123]*18;m[(sa,0)]=[8,9,10]
    return m
fixtures=[]
def positive(label,m,f,fuel):
    result=execute(m,f,fuel);assert result==model(m,f)
    assert all(len(result[a])==len(m[a])for a in m)
    assert all(result[a]==m[a]for a in m if a not in{(1,0),(62,0),*((sa,1)for sa in slots)})
    assert result[(1,0)][62]==(STEP if m[(1,0)][62]>=LIMIT else(m[(1,0)][62]+STEP)%MOD)
    fixtures.append({'case':label,'expected':'success_equal_memory_and_frame','passed':True})
def refusal(label,m,f,fuel):
    try:execute(m,f,fuel)
    except ValueError:fixtures.append({'case':label,'expected':'checked_failure','passed':True});return
    raise AssertionError('expected failure '+label)
for base in(0,LIMIT-1,LIMIT,MOD-1):
    for top in(0,BASE,MOD-1):
        for f in(0,1,MOD-1):positive('boundary base='+str(base)+' top='+str(top)+' flag='+str(f),memory(base,top),f,3)
positive('modular zero-count header',memory(LIMIT,0,MOD-8,0),0,1)
positive('modular cursor wraps into header words',memory(LIMIT,BASE,0,MOD-2),1,3)
m=memory(0,BASE);m[(62,0)]=[]
positive('ordinary nonzero flag needs no PT0 room',m,1,1)
m=memory(0,BASE)
for sa in slots:m[(sa,1)]=[]
positive('ordinary branch needs no scratch-table capacity',m,1,1)
refusal('zero fuel rejects',memory(0,0),0,0)
refusal('wrap insufficient finite loop fuel',memory(LIMIT,0),0,2)
m=memory(0,0);m[(1,0)]=m[(1,0)][:62];refusal('CTL62 load derives room',m,0,3)
m=memory(0,0);m[(62,0)]=[];refusal('persistent top requires PT0 store room',m,1,3)
m=memory(0,BASE);m[(62,0)]=[];refusal('zero flag requires saved PT0 read',m,0,3)
for index,sa in enumerate(slots):
    m=memory(LIMIT,BASE);m[(sa,1)]=m[(sa,1)][:17]
    refusal('each of19 wrap arrays retains checked bound '+str(sa),m,1,3)
for field in('full_physical_name_reset_correspondence_complete','proof_acceptance','full_port_complete','compiler_kernel_or_coqdep_run'):
    check('candidate preserves open flag '+field,fixed[str(C/'name-promotion-f9-scratch-reset-execution-source-v1.json')][field]is False)
for output,value in(
 ('checks.json',{'schema':'f9_independent_source_checks_v1','source_checks':checks,'source_check_count':len(checks),
    'python_transcription_fixtures':fixtures,'fixture_count':len(fixtures),
    'fixture_successes':sum(f['expected'].startswith('success')for f in fixtures),
    'fixture_refusals':sum(f['expected']=='checked_failure'for f in fixtures),
    'lexical_dependency_analysis_not_coqdep':True,'Rocq_Lean_or_kernel_executed':False,
    'original_artifact_or_runtime_access':False,'proof_acceptance':False,'full_port_complete':False}),
 ('reviewed-input-pins.json',{'schema':'f9_independent_source_input_pins_v1','files':files,'count':len(files),'original_descriptor_paths_followed':False}),
 ('source-anchors.json',{'schema':'f9_independent_source_anchors_v1','anchors':anchors})):
    with(OUT/output).open('x')as f:json.dump(value,f,sort_keys=True,indent=2,allow_nan=False);f.write('\n')
print(json.dumps({'checked_files':len(files),'source_checks':len(checks),'python_transcription_fixtures':len(fixtures),
                  'successes':sum(f['expected'].startswith('success')for f in fixtures),'refusals':sum(f['expected']=='checked_failure'for f in fixtures),
                  'compiler_kernel_run':False,'full_port_complete':False}))
