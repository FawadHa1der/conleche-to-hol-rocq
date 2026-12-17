"""Run from checkout root. Static comparison only. Never evaluates proof terms."""
from pathlib import Path
from hashlib import sha256
import re, os, json, subprocess

root = Path('rocq')
evidence = Path('verification/cloud/evidence/x64-rom-capacity-prefix-v1')
if not __debug__:
    raise RuntimeError('run without optimization')

def src(name):
    return (root / (name+'.v')).read_text()

def digest(name):
    return sha256((root / (name+'.v')).read_bytes()).hexdigest()

def literals(name, field, length, expected):
    raw=src(name).split('Definition '+field+' : list Z :=',1)[1].split('].',1)[0]
    blob=bytes(map(int,re.findall(r'\d+',raw)))
    assert len(blob)==length and sha256(blob).hexdigest()==expected
    return blob

def decode(mem, address):
    fd=os.memfd_create('inert binary data')
    try:
        assert os.write(fd,mem)==len(mem)
        dump=subprocess.check_output(['/usr/bin/objdump','-D','-b','binary','-m','i386:x86-64','-M','intel','-w',f'--adjust-vma={address}',f'/proc/self/fd/{fd}'],pass_fds=(fd,),text=True)
    finally:
        os.close(fd)
    entries={}
    off=0
    for s in dump.splitlines():
        if '\t' not in s: continue
        where,raw,op=s.split('\t')
        assert int(where.strip(':'),16)-address==off
        code=bytes.fromhex(raw)
        assert code==mem[off:off+len(code)] and '(bad)' not in op
        entries[off]=(len(code),op.split())
        off+=len(code)
    assert off==len(mem)
    return entries

def jumps(table):
    return {off:(op[0],int(op[-1],16)) for off,(_,op) in table.items() if op[0]=='call' or op[0].startswith('j')}

def shapes(name, key, pred):
    result={}
    for ident, off, width, op in re.findall(r'^Lemma '+key+r'_(\d+) b : '+pred+r' b (\d+) (\d+) (.+)\.$',src(name),re.M):
        assert off==ident and int(off) not in result
        result[int(off)]=(int(width),op)
    return result

def queries(report,selection,outcome):
    combined=[]; local=0
    for module in selection:
        code=src(module)
        assert not re.search(r'\b(?:Axiom|Parameter|Admitted|Abort|admit|exact_no_check|vm_cast_no_check|native_cast_no_check)\b',code)
        names=re.findall(r'^(Local )?(?:Theorem|Lemma|Corollary) (\w+)',code,re.M)
        assert len(names)==code.count('Qed.')
        local+=sum(bool(private) for private,_ in names)
        combined.extend(f'ConLeche.{module}.{module}.{name}' for private,name in names if not private)
    reports=src(report).split('Print Assumptions ')
    assert len(reports)==2
    found=reports[1].strip().removesuffix('.').split()
    assert found==combined and (len(combined),local)==outcome
    print(report,len(combined),'public,',local,'local')
    return found

checks=json.loads((evidence/'queries.json').read_text())
delta=json.loads((evidence/'delta.json').read_text())['changed']
cap=queries(checks['report'],list(checks['queries']),(64,10))
assert checks['report_sha256']==digest(checks['report'])
assert sum(checks['queries'].values(),[])==cap
for module in [checks['report'],*checks['queries']]:
    assert delta[module]['sha256']==digest(module)
pin_modules=['X64PinNumericBytes','X64PinNumericStart','X64PinNumericLoop','X64DriverNumericPins']
pin_evidence = Path(__file__).resolve().parent
pin_manifest = json.loads((pin_evidence.parent/'agua-worker-pins-build-v1/queries.json').read_bytes())
pin_delta = json.loads((pin_evidence/'delta.json').read_bytes())['changed']
assert list(pin_manifest['queries']) == pin_modules
assert pin_manifest['report'] == 'X64AlignedPinsAssumptions'
assert pin_manifest['report_sha256'] == digest(pin_manifest['report'])
pins_report = queries(pin_manifest['report'],pin_modules,(52,3))
assert pins_report == sum(pin_manifest['queries'].values(),[])
for name in [*pin_modules, pin_manifest['report']]:
    assert pin_delta[name]['sha256'] == digest(name)
premises=[re.search(r'Theorem mapped_\w+ (.+?)let G :=',src('X64DriverNumeric'+key),re.S)[1] for key in ('CheckA','Capacity','Pins')]
assert len(set(premises))==1 and premises[0].count('->')==4
print('Four premises unchanged. Source pins match.')
front=literals('X64CheckACapBytes','checkACapBytes',42,'2b4bf9437116f39d7ab20cc5d87928c0513f7f692717b06ae4da6fcb3dc4763e')
loop=literals('X64CheckAPinBytes','checkAPinBytes',177,'a112eaa2ee91fb9bb9b47d82252a9ec5d7ab8407f235a5de304fee3b3e306cbf')
body=literals('X64CapELF','capELFOctets',6615,'fc1c108e7b3cc5e95b3cbbc7f0370afbde7c09ba15fbfb0401555e2a6756bac3')
call=decode(front,1844407)
pins=decode(loop,1844449)
guard=decode(body,1825663)
p=shapes('X64CheckAPinBytes','pin_op','PinEncoding')
assert p==shapes('X64PinNumericBytes','pin_code','PinCode')
for actual,expected in [(call,shapes('X64CheckACapBytes','cap_op','CapEncoding')),(pins,p)]:
    assert {o:t[0] for o,t in actual.items()}=={o:t[0] for o,t in expected.items()}
assert jumps(call)=={13:('jb',1763538),31:('jb',1763538),37:('call',1825663)}
assert jumps(pins)=={52:('jae',1844510),54:('jmp',1763547),59:('jmp',1844611),70:('jae',1844602),84:('jae',1763547),111:('jae',1763547),129:('jne',1763547),145:('jb',1763538),151:('jmp',1844510),166:('jb',1763538),172:('call',2382393)}
for data,base,table in [(front,1844407,call),(loop,1844449,pins)]:
    for index,(_,target) in jumps(table).items():
        width=table[index][0]
        count=1 if width==2 else 4
        disp=int.from_bytes(data[index+width-count:index+width], 'little',signed=True)
        assert base+index+width+disp==target
        if data==front:
            assert f'(capOffset b {index}) {width}) (W ({disp}))' in src('X64CapNumericCall')
        else:
            assert re.search(r'transferred b '+str(index)+' '+str(width)+r' [^\n]*?\(?'+str(disp)+r'\)?\n',src('X64PinNumericBytes'))
assert len(call)==9 and len(pins)==30
print('All 39 front and pin instructions align. All 14 signed transfers checked.')
rows=re.findall(r'Group (true|false) (true|false) (\d+) \((-?\d+)\)',src('X64CheckerCapGroups'))
assert len(rows)==181
pos=4
assert body[:4]==bytes.fromhex('4883ec08')
for high,minus,disp,rel in rows:
    h=high=='true'
    m=minus=='true'
    fragment=bytes.fromhex('48c7c34002000048b8')+((2**61-18) if m else (2**62)).to_bytes(8,'little')
    if h: fragment+=bytes.fromhex('48c7c1010000004883e101')
    fragment+=bytes.fromhex('498b8ccf' if h else '498b8f' if m else '493b87')+int(disp).to_bytes(4,'little',signed=True)
    if m: fragment+=bytes.fromhex('4883e912')
    if h or m: fragment+=bytes.fromhex('4839c8')
    fragment+=bytes.fromhex('0f86')+int(rel).to_bytes(4,'little',signed=True)
    assert body[pos:pos+len(fragment)]==fragment
    pos+=len(fragment)
    assert 1825663+pos+int(rel)==1763554
assert pos==6453 and sum(4<=off<pos for off in guard)==943
assert list(jumps(guard).values())==[('jbe',1763554)]*181+[(j,1763554) for j in ['jb','je','je','jbe','jbe']]+[('jmp',1825663+6610)]
assert body[6594:]==bytes.fromhex('48c7c000000000eb0748c7c0000000004883c408c3')
assert len(guard)-1==968
assert sum(off<61 and off not in (54,59) for off in pins)==7
assert sum(61<=off<153 for off in pins)==17
assert sum(off in (61,70) or off>=153 for off in pins)==6
assert 10957+9+968==11934 and 11934+7+21375*17+6==375322
print('181 groups matched, 186 guard branches to abort, one skip,',sum(op[0]=='and' for _,op in guard.values()),'AND instructions.')
print('Success path instruction counts are 11934 and 375322 under the existing cut. Source check only.')
