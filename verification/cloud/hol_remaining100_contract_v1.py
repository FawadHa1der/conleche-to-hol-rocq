"""Pure source/recipe/term contract; no producer, process, runner or lock imports."""
import hashlib
import json
from pathlib import Path
import re
import shlex

import hol_export_ownership_v1 as ownership

CLOUD = Path(__file__).absolute().parent
ROOT = CLOUD.parent.parent
CONTRACT_SHA = '87d4a7cbf637a23906d736ba707cf55305c0e8618833dd1b57b63eec0f8c1abf'
RUNNER_SHA = 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'
STATUS = 'fresh_remaining100_exact516_exports_and_state_extension_passed'
SCOPE = 'Fresh mathematical prefix242 plus 100 unchanged selected sources; not historical registry446, stage2, or full port acceptance.'
CONTROL_NAMES = ('remaining100_prestate.ml', 'remaining100_exports.ml', 'remaining100_ledger.ml')


def require(value, message):
    if not value:
        raise ValueError(message)


def mapping_sha(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def load_contract(snapshot):
    return snapshot.json(CLOUD / 'remaining100-contract-v1.json', CONTRACT_SHA)


def source_contract(snapshot, data):
    """Re-derive ownership from original source arrays and historical exporters."""
    design = snapshot.json(CLOUD / 'hol-after-242-reconstruction-design-v2.json',
                           data['pin_paths'][str(CLOUD / 'hol-after-242-reconstruction-design-v2.json')])
    sources = data['sources']
    require(len(sources) == 100 and len({s['unit'] for s in sources}) == 100, 'wrong mathematical source count')
    require(len(data['prior_math_units']) == len(set(data['prior_math_units'])) == 242, 'wrong prior mathematical prefix')
    available = set(data['prior_math_units']) | {'Hol_loader', 'Hol_fast'}
    expected = []
    for cohort, original in zip(data['cohorts'], design['cohorts']):
        selected = [s for s in sources if s['cohort'] == cohort['cohort']]
        require([s['unit'] for s in selected] == original['source_order'], 'changed historical source sequence')
        texts = {}
        for source, old in zip(selected, original['sources']):
            require(source['source_sha256'] == old['source_sha256'] and
                    source['source'] == str(ROOT / old['source']) and
                    source['compiled_filename'] == old['compiled_filename'], 'source selection differs')
            texts[source['unit']] = snapshot.read(source['source'], source['source_sha256']).decode()
            opens = old.get('proposed_reconstructed_ordered_opens', ['Hol_fast', 'Con_leche'])
            require(source['opens'] == opens, 'changed ordered compiler opens')
            require(set(source['dependencies']) <= available and set(opens) <= available, 'unavailable namespace or runtime dependency')
            require(source['compiled_filename'] == source['unit'].lower() + '.ml', 'invalid staged OCaml unit filename')
            available.add(source['unit'])
        ledger = snapshot.json(ROOT / cohort['exact_export_ledger'], cohort['exact_export_ledger_sha256'])
        producer = snapshot.read(ROOT / cohort['export_ownership_producer'], cohort['export_ownership_producer_sha256']).decode()
        assigned = ownership.assign_exports(producer, cohort['export_ownership_variable'], texts, ledger)
        ownership.verify_partition(original['sources'], ledger, assigned)
        expected += [{**row, 'source_binding': binding['source_binding'], 'cohort': cohort['cohort']}
                     for row, binding in zip(ledger, assigned)]
    require(len(expected) == len({e['name'] for e in expected}) == 516 and expected == data['exports'], 'wrong exact 516 export ownership/conclusions')
    require(sum('.' not in e['name'] for e in expected) == 10, 'unqualified historical names changed')
    # Four selected standalone sources use their recorded implicit opens,
    # with unchanged explicit source opens. Do not invent a cumulative scope.
    def proposal(name):
        path=ROOT/'verification/logs'/name
        return snapshot.json(path,data['pin_paths'][str(path)])
    protocol=proposal('hol-native-promise-protocol-build-proposal-v4.json')
    protocol_selected=proposal('hol-native-promise-protocol-build-proposal-v13.json')
    force=proposal('hol-native-promise-force-source3gib-build-proposal-v1.json')
    cache=proposal('hol-native-promise-force-cache-build-proposal-v1.json')
    stage=proposal('hol-native-dynamic-restore-stage1-build-proposal-v1.json')
    commands=[protocol['new_sources'][0]['command'],force['command'],cache['command'],
              next(x['command']for x in stage['new_sources']if x['compiled_name']=='source_success_refinement.ml')]
    for source,command in zip(sources[-4:],commands):
        require([command[i+1]for i,arg in enumerate(command)if arg=='-open']==source['opens']==['Hol_fast','Con_leche'],
                'standalone historical implicit opens differ')
    for source,record in zip(sources[-4:-1],[protocol_selected['source'],force['source'],cache['source']]):
        require(record['sha256']==source['source_sha256'] and Path(record['path']).name==Path(source['source']).name,
                'standalone selected historical source differs')
    # The generated control is derived byte-for-byte from the exact source owners.
    text = snapshot.read(CLOUD / 'remaining100_exports.ml').decode()
    pairs = re.findall(r'^  \("([^"\n]+)",([A-Z][A-Za-z0-9_]*\.[A-Za-z0-9_\']+)\);$', text, re.M)
    require(pairs == [(e['name'], e['source_binding']) for e in expected], 'actual ML export bindings differ')
    return sources, expected


def child_environment(data, build):
    prefix = Path(data['prefix']); core = Path(data['ancestor_builds'][0]['build'])
    return {'PATH': str(prefix/'bin') + ':/usr/bin:/bin', 'OCAMLLIB': str(prefix/'lib/ocaml'),
            'OCAMLPATH': str(prefix/'lib'), 'CAML_LD_LIBRARY_PATH': str(prefix/'lib/stublibs'),
            'HOLLIGHT_DIR': str(core), 'HOME': str(build/'runtime-home'), 'TMPDIR': str(build/'runtime-tmp'),
            'LANG': 'C', 'LC_ALL': 'C', 'TZ': 'UTC'}


def recipe(data, build, core_result):
    build = Path(build); prefix = Path(data['prefix'])
    dirs = {k: Path(v) for k,v in core_result['package_dirs'].items()}
    stdlib = Path(core_result['stdlib']); core = Path(data['ancestor_builds'][0]['build'])
    require(stdlib.is_absolute() and prefix in stdlib.parents and all(prefix in p.parents for p in dirs.values()), 'toolchain paths escape selected prefix')
    include = ['-I', str(stdlib), '-I', str(stdlib/'unix'), '-I', str(dirs['zarith'])]
    for row in data['ancestor_builds']:
        include += ['-I', row['build']]
    include += ['-I', str(build)]
    pp = shlex.join([str(prefix/'bin/camlp5r'), '-I', str(dirs['camlp5']), 'pa_lexer.cmo', 'pa_extend.cmo', 'q_MLast.cmo', '-I', str(core), 'pa_j.cmo'])
    env = child_environment(data, build)
    wrapper = ['/usr/bin/env', '-i'] + [k+'='+v for k,v in sorted(env.items())]
    rows = []
    def add(label, tool, arguments, outputs, seconds):
        rows.append({'label': label, 'command': wrapper + [str(prefix/'bin'/tool)] + arguments,
                     'underlying_executable': str(prefix/'bin'/tool), 'child_environment': env,
                     'outputs': [str(p) for p in outputs], 'seconds': seconds})
    def compile(unit, opens, preprocess=True):
        name = unit.lower(); args = ['-w','-a', *include]
        for opened in opens:
            args += ['-open', opened]
        if preprocess:
            args += ['-pp', pp]
        add('compile_'+unit, 'ocamlc', args + ['-c', name+'.ml', '-o', name+'.cmo'],
            [build/(name+'.cmo'),build/(name+'.cmi')],90)
    compile('Remaining100_prestate', [], False)
    for row in data['sources']:
        compile(row['unit'], row['opens'])
    compile('Remaining100_exports', [])
    compile('Remaining100_ledger', [])
    oldlink = data['prior_link_command']; objects = oldlink[oldlink.index('zarith.cma')+1:-2]
    require(objects and all(Path(p).is_absolute() and p.endswith('.cmo') for p in objects), 'invalid pinned prior link objects')
    new = [str(build/'remaining100_prestate.cmo')] + [str(build/(s['unit'].lower()+'.cmo')) for s in data['sources']]
    new += [str(build/'remaining100_exports.cmo'), str(build/'remaining100_ledger.cmo')]
    require(len(set(objects + new)) == len(objects + new), 'duplicate linked object')
    add('link','ocamlc',include + ['unix.cma','zarith.cma',*objects,*new,'-o','remaining100.byte'],[build/'remaining100.byte'],90)
    add('objinfo','ocamlobjinfo',[str(build/'remaining100.byte')],[],30)
    add('remaining100_replay','ocamlrun',[str(build/'remaining100.byte')],[],1200)
    require(len(rows)==106,'wrong concrete command count')
    return rows


def unhex(encoded):
    require(isinstance(encoded,str) and re.fullmatch(r'(?:[0-9a-f]{2})+',encoded), 'invalid lowercase even hexadecimal encoding')
    return bytes.fromhex(encoded)


def natural(text):
    require(isinstance(text,str) and re.fullmatch(r'0|[1-9][0-9]*',text), 'noncanonical natural number')
    return int(text)


class Decoder:
    def __init__(self,data,types=None,constants=None):
        self.data=data;self.i=0;self.types=types;self.constants=constants
    def char(self):
        require(self.i<len(self.data),'truncated term encoding');c=self.data[self.i];self.i+=1;return chr(c)
    def expect(self,c):
        require(self.char()==c,'wrong encoding delimiter')
    def atom(self):
        start=self.i
        while self.i<len(self.data) and 48<=self.data[self.i]<=57:self.i+=1
        n=natural(self.data[start:self.i].decode('ascii'));self.expect(':')
        value=self.data[self.i:self.i+n];require(len(value)==n,'truncated atom');self.i+=n
        return value.decode('utf-8')
    def ty(self):
        kind=self.char();name=self.atom()
        if kind=='v':return ('var',name)
        require(kind=='t','unknown type constructor encoding');self.expect('[');args=[]
        while self.i<len(self.data) and self.data[self.i]!=ord(']'):args.append(self.ty())
        self.expect(']')
        if self.types is not None:require(name in self.types and len(args)==self.types[name],'unregistered type or wrong arity')
        return ('con',name,tuple(args))
    @staticmethod
    def instance(schema,actual):
        work=[(schema,actual)];subst={}
        while work:
            a,b=work.pop()
            if a[0]=='var':
                require(a[1] not in subst or subst[a[1]]==b,'inconsistent constant type instance');subst[a[1]]=b
            else:
                require(a[:2]==b[:2] and len(a[2])==len(b[2]),'wrong registered constant type')
                work.extend(zip(a[2],b[2]))
    def term(self):
        kind=self.char()
        if kind in ('v','c'):
            name=self.atom();ty=self.ty();value=(name,ty)
            if kind=='c' and self.constants is not None:
                require(name in self.constants,'unregistered term constant');self.instance(self.constants[name],ty)
            return ty,({value}if kind=='v'else set()),(value if kind=='v'else None)
        require(kind in ('a','l'),'unknown term constructor');self.expect('(');left=self.term();self.expect(')');self.expect('(');right=self.term();self.expect(')')
        if kind=='a':
            require(left[0][:2]==('con','fun') and len(left[0][2])==2 and left[0][2][0]==right[0],'ill-typed application')
            return left[0][2][1],left[1]|right[1],None
        require(left[2] is not None,'abstraction binder is not a variable')
        return ('con','fun',(left[0],right[0])),right[1]-{left[2]},None


def validate_state(rows, exports):
    types={};constants={}
    for i,row in enumerate(rows['TYPE']):
        require(len(row)==3 and row[0]==str(i),'invalid type registry index/shape')
        name=unhex(row[1]).decode();require(name not in types,'duplicate type registry entry');types[name]=natural(row[2])
    require(types,'empty type registry')
    for i,row in enumerate(rows['CONSTANT']):
        require(len(row)==3 and row[0]==str(i),'invalid constant registry index/shape')
        name=unhex(row[1]).decode();require(name not in constants,'duplicate constant registry entry')
        parser=Decoder(unhex(row[2]),types);constants[name]=parser.ty();require(parser.i==len(parser.data),'trailing constant type')
    require(constants,'empty constant registry')
    def term(encoded,free):
        p=Decoder(unhex(encoded),types,constants);ty,variables,_=p.term()
        require(p.i==len(p.data) and ty==('con','bool',()) and len(variables)==free,'wrong conclusion type/free variables/trailing bytes')
    terms={k:[] for k in ('AXIOM','DEFINITION','REWRITE')}
    last_kind=-1
    for row in rows['TERM']:
        require(len(row)==5,'invalid state term row shape');kind,index,hyp,free,encoded=row
        require(kind in terms and index==str(len(terms[kind])) and hyp=='0','state theorem order or hypotheses')
        current=list(terms).index(kind);require(current>=last_kind,'state theorem kinds reordered');last_kind=current
        term(encoded,natural(free));terms[kind].append({'free_variables':natural(free),'conclusion_encoding':unhex(encoded).decode()})
    for name,encoded in exports:term(encoded,0)
    return terms,{'TYPE':rows['TYPE'],'CONSTANT':rows['CONSTANT']}


def read_prior(snapshot,path):
    digest=hashlib.sha256();count=0;last=None;passes=0
    rows={k:[] for k in ('TYPE','CONSTANT','TERM')}
    for line in snapshot.lines(path):
        require(not any(x in line for x in ('Fatal error:','Error in included file','Exception:')),'prior runtime exception')
        if line.startswith(('CLOUD_','[NATIVE ')):digest.update(line.encode());count+=1
        for kind in rows:
            if line.startswith('CLOUD_STATIC32_'+kind+'\t'):rows[kind].append(line.rstrip('\n').split('\t')[1:])
        if line.startswith('CLOUD_STATIC32_PASS '):passes+=1
        last=line.rstrip('\n')
    require(passes==1 and last=='CLOUD_STATIC32_PASS exports=137 axioms=3 definitions=1555 rewrites=34 new_definitions=32','prior runtime final marker')
    terms,state=validate_state(rows,[])
    require({k:len(v)for k,v in terms.items()}=={'AXIOM':3,'DEFINITION':1555,'REWRITE':34},'wrong prior state counts')
    return {'audit_lines_sha256':digest.hexdigest(),'audit_line_count':count,'terms':terms,'state':state}


def audit_log(snapshot,path,expected,prior,prior_ledger_sha):
    prefix=hashlib.sha256();prefix_count=0;prior_done=False;exports=[];closed=[]
    rows={k:[] for k in ('TYPE','CONSTANT','TERM')};audit=False;final=None;state_phase=-1
    for line in snapshot.lines(path):
        require(not any(x in line for x in ('Fatal error:','Error in included file','Exception:')),'runtime exception marker')
        raw=line.rstrip('\n')
        if not prior_done:
            require(not raw.startswith('CLOUD_REMAINING100'),'new audit before prior completion')
            if line.startswith(('CLOUD_','[NATIVE ')):prefix.update(line.encode());prefix_count+=1
            if line.startswith('CLOUD_STATIC32_PASS '):
                prior_done=True
                require((prefix.hexdigest(),prefix_count)==(prior['audit_lines_sha256'],prior['audit_line_count']),'same-process prior audited lines changed')
            continue
        require(final is None,'bytes after final pass marker')
        if raw.startswith('CLOUD_REMAINING100_EXPORT\t'):
            require(not audit,'export after closure phase');exports.append(raw.split('\t')[1:])
        elif raw=='CLOUD_REMAINING100_EXPORTS_PASS exports=516':
            require(not audit and exports==[[e['name'],e['conclusion_hex']]for e in expected],'wrong exact export names/order/conclusions');audit=True
        elif raw.startswith('CLOUD_REMAINING100_CLOSED\t'):
            require(audit and not any(rows.values()),'closure phase order');closed.append(raw.split('\t')[1:])
        elif any(raw.startswith('CLOUD_REMAINING100_'+k+'\t')for k in rows):
            require(audit and closed==[[e['name'],'0','0']for e in expected],'missing/nonempty export closure')
            for k in rows:
                if raw.startswith('CLOUD_REMAINING100_'+k+'\t'):
                    phase=('TERM','TYPE','CONSTANT').index(k);require(phase>=state_phase,'state/registry phases reordered');state_phase=phase
                    rows[k].append(raw.split('\t')[1:])
        elif raw.startswith('CLOUD_REMAINING100_PASS '):
            require(audit,'pass before exports');final=re.fullmatch(r'CLOUD_REMAINING100_PASS exports=516 axioms=3 definitions=(\d+) rewrites=34 new_definitions=(\d+)',raw)
            require(final is not None,'invalid measured final counts')
        else:
            require(not raw.startswith(('CLOUD_','[NATIVE ')),'unexpected audit marker or duplicate prior phase')
    require(prior_done and final is not None,'missing prior/final pass')
    terms,state=validate_state(rows,exports);delta=natural(final[2])
    require(len(exports)==len(expected)==516 and closed==[[e['name'],'0','0']for e in expected],'incomplete closed exports')
    require({k:len(v)for k,v in terms.items()}=={'AXIOM':3,'DEFINITION':natural(final[1]),'REWRITE':34},'state counts differ')
    require(terms['AXIOM']==prior['terms']['AXIOM'] and terms['REWRITE']==prior['terms']['REWRITE'] and
            terms['DEFINITION'][delta:]==prior['terms']['DEFINITION'] and len(terms['DEFINITION'])-delta==1555,'prior ordered term state changed')
    for kind in state:
        require({tuple(r[1:])for r in prior['state'][kind]}<={tuple(r[1:])for r in state[kind]},'prior registry entry changed')
    return {'exports':expected,'terms':terms,'state':state,'new_definitions_observed':delta,
            'embedded_static32_ledger_sha256':prior_ledger_sha,'prior_audit_lines_sha256':prior['audit_lines_sha256'],
            'prior_audit_line_count':prior['audit_line_count']}


def check_tool_identities(snapshot,data):
    for path,identity in data['selected_executable_identities'].items():
        _,actual=snapshot.bind(path)
        require(str(actual)==identity['canonical_path'],'selected executable alias retargeted: '+path)
        snapshot.file(path,identity['sha256'])
