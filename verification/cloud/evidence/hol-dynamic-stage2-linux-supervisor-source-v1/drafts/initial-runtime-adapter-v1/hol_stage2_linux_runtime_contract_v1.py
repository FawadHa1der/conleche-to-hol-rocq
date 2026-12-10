"""Pure raw-state/protocol gates for the finite stage2 supervisor candidate."""
import hashlib
import json
from hol_stage2_linux_audit_v1 import audit_log, validate_full_state, require, natural, contract_from_bytes

PHASES=('BASELINE','POSTAUDIT','TERMINAL')


def mapping_sha(value):
    return hashlib.sha256(json.dumps(value,sort_keys=True,separators=(',',':')).encode()).hexdigest()


def state_from_log(text, phase):
    """Decode one complete phase. Gates refuse any trailing partial log row."""
    require(type(text)is str and phase in PHASES,'invalid log or phase')
    require('\r'not in text and '\x00'not in text,'invalid log framing')
    require(text.endswith('\n'),'incomplete trailing log row')
    require(not any(marker in text for marker in ('CLOUD_STAGE2_CHILD_FAILURE','CLOUD_STAGE2_TERMINAL_FAILURE','Fatal error:','Exception:')),'runtime failure in log')
    complete=text
    states={p:{'TYPE':[],'CONSTANT':[],'TERM':[]}for p in PHASES}
    ended={};ranks={p:0 for p in PHASES};current=-1;beginnings={};endings={};audit_positions=[];audit_pass=[]
    for line_number,line in enumerate(complete[:-1].split('\n')):
        if 'DYNAMIC RESTORE STAGE2'in line:
            audit_positions.append(line_number)
            if line.startswith('[DYNAMIC RESTORE STAGE2 EXPORT AUDIT PASS] '):audit_pass.append(line_number)
        if 'CLOUD_STAGE2_STATE'not in line:continue
        fields=line.split('\t');label=fields[0]
        require(label in ('CLOUD_STAGE2_STATE_TERM','CLOUD_STAGE2_STATE_TYPE','CLOUD_STAGE2_STATE_CONSTANT','CLOUD_STAGE2_STATE_END'),'unknown state label')
        require(len(fields)>1 and fields[1]in PHASES,'unknown state phase')
        p=fields[1];index=PHASES.index(p)
        require(index>=current and p not in ended,'repeated/reordered complete phase')
        if index>current:
            require(index==current+1 and (current<0 or PHASES[current]in ended),'missing prior full state phase')
            current=index
            beginnings[p]=line_number
        kind=label.removeprefix('CLOUD_STAGE2_STATE_');rank={'TERM':0,'TYPE':1,'CONSTANT':2,'END':3}[kind]
        require(rank>=ranks[p],'state row kind reordered');ranks[p]=rank
        if kind=='END':
            require(len(fields)==7,'wrong state END width')
            counts=tuple(natural(v)for v in fields[2:])
            rows=states[p]
            actual=tuple(sum(row[0]==k for row in rows['TERM'])for k in ('AXIOM','DEFINITION','REWRITE'))+(len(rows['TYPE']),len(rows['CONSTANT']))
            require(counts==actual,'state END omits/exaggerates actual rows')
            validate_full_state(rows);ended[p]=counts;endings[p]=line_number
        else:
            require(len(fields)==(7 if kind=='TERM'else 5),'wrong state record width')
            states[p][kind].append(fields[2:])
    if audit_positions:
        require('BASELINE'in endings and endings['BASELINE']<min(audit_positions),'stage2 audit before complete baseline state')
    if 'POSTAUDIT'in beginnings:
        require(len(audit_pass)==1 and audit_pass[0]<beginnings['POSTAUDIT'] and max(audit_positions)<beginnings['POSTAUDIT'],'post-state before complete exact audit or audit after post-state')
    return states[phase]if phase in ended else None


def registry(text, expected):
    require(type(text)is str and text.endswith('\n')and '\r'not in text,'incomplete registry framing')
    names=text[:-1].split('\n')
    require(names==sorted(set(names))and all(n and n[0].isupper()and all(c.isalnum()or c=='_'for c in n)for n in names),'invalid registry names/order')
    require(type(expected)is list and expected==sorted(set(expected)),'invalid metadata-derived exact registry')
    require(names==expected,'observed registry differs from complete provider/link metadata')
    return names


def baseline_gate(log, expected_state, registry_text, expected_registry):
    state=state_from_log(log,'BASELINE');require(state is not None,'incomplete BASELINE state')
    validate_full_state(expected_state)
    require(state==expected_state,'fresh complete baseline differs from accepted342 state')
    require('DYNAMIC RESTORE STAGE2'not in log and '\tPOSTAUDIT\t'not in log and '\tTERMINAL\t'not in log,'baseline gate after unauthorized later phase')
    units=registry(registry_text,expected_registry)
    return {'state':state,'units':units,'validation_sha256':mapping_sha({'state':state,'units':units})}


def postaudit_gate(log, contract_bytes, baseline_state):
    state=state_from_log(log,'POSTAUDIT');require(state is not None,'incomplete POSTAUDIT state')
    require(state_from_log(log,'BASELINE')==baseline_state,'embedded baseline differs from authenticated baseline')
    require('\tTERMINAL\t'not in log,'terminal fork preceded post-audit ACK')
    audit=audit_log(log,contract_bytes,baseline_state,state)
    return {'state':state,'audit':audit,'validation_sha256':mapping_sha({'state':state,'audit':audit})}


def terminal_gate(log, contract_bytes, baseline_state, postaudit_state, registry_text, baseline_units, load_units):
    state=state_from_log(log,'TERMINAL');require(state is not None,'incomplete TERMINAL state')
    require(state_from_log(log,'BASELINE')==baseline_state and state_from_log(log,'POSTAUDIT')==postaudit_state,'embedded earlier state changed')
    require(state==postaudit_state,'terminal fork changed the audited full state')
    require(len(load_units)==len(set(load_units))==35 and not set(baseline_units)&set(load_units),'invalid exact35 registry extension')
    require(load_units==contract_from_bytes(contract_bytes)['exact_load_order'],'load units differ from frozen exact35 order')
    units=registry(registry_text,sorted(baseline_units+load_units))
    audit=audit_log(log,contract_bytes,baseline_state,state)
    return {'state':state,'units':units,'audit':audit,'validation_sha256':mapping_sha({'state':state,'units':units,'audit':audit})}
