"""Finite source/model checks only; Lean declarations are never compiled here."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib
import itertools
import json
import re
import runpy
import sys

H=Path(__file__).resolve().parent;C=H.parents[1]
SOURCE=H/'ModuleDataHeader.lean'
PROVIDER=C/'evidence/native-explicit-e7-provider-plan-source-v2/provider_plan.py'
assert hashlib.sha256(PROVIDER.read_bytes()).hexdigest()=='d83988cf29e75f08e0b701e4b43ce39832148e4e0d49996c729903f39a552ed2'
P=runpy.run_path(str(PROVIDER))
checks=[]
def check(name,condition):
    if not condition:raise AssertionError(name)
    checks.append(name)
def valid_component(part):
    try:raw=part.encode('utf-8','strict')
    except UnicodeError:return False
    return 0<len(raw)<=255 and not any(c in part for c in ('\x00','.','/','\\'))
def module_parts(name):
    fuel=128;parts=[]
    while name[0]=='str':
        if fuel==0 or not valid_component(name[2]):raise ValueError('unsupported name')
        fuel-=1;parts.insert(0,name[2]);name=name[1]
    if name!=('anonymous',)or not parts:raise ValueError('unsupported name')
    return parts
def named(parts):
    name=('anonymous',)
    for part in parts:name=('str',name,part)
    return name
def project_import(value):return {k:value[k]for k in ('module','importAll','isExported','isMeta')}
def restore_import(value):return project_import(value)
def import_json(value):return {'module':module_parts(value['module']),'isExported':value['isExported'],'isMeta':value['isMeta'],'importAll':value['importAll']}
def from_module_data(value):
    if len(value['imports'])>16384:raise ValueError('too many imports')
    return {'isModule':value['isModule'],'imports':[import_json(project_import(i))for i in value['imports']]}
def row(name,all=False,exported=True,meta=False):return {'module':name,'importAll':all,'isExported':exported,'isMeta':meta}

for flags in itertools.product((False,True),repeat=3):
    value=row(named(['ConLeche','Kernel','Name']),*flags)
    check('import inverse '+str(flags),restore_import(project_import(value))==value)
    output=from_module_data({'isModule':True,'imports':[value]})
    status,imports=P['header'](output,'fictional actual ModuleData projection')
    check('provider flags '+str(flags),status is True and imports==[('ConLeche.Kernel.Name',flags[1],flags[2],flags[0])])

first=row(named(['Init']),False,True,False);second=row(named(['Init']),True,False,True)
output=from_module_data({'isModule':True,'imports':[first,second,first]})
check('exact four import fields',all(set(i)=={'module','isExported','isMeta','importAll'}for i in output['imports']))
check('exact two header fields',set(output)=={'isModule','imports'})
check('duplicate order and multiplicity',P['header'](output,'duplicate imports')[1]==[('Init',True,False,False),('Init',False,True,True),('Init',True,False,False)])
check('default IR signature retained',P['header'](from_module_data({'isModule':False,'imports':[]}),'default signature')==(False,[]))
check('no forced source header equality for IR',from_module_data({'isModule':False,'imports':[]})!=output)
check('unused payload fields not projected',from_module_data({'isModule':True,'imports':[first],'constants':['fictional-A']})==from_module_data({'isModule':True,'imports':[first],'constants':['fictional-B']}))

for parts in(['Lean','Environment'],['é'*127+'x'],['a']*128):
    name=named(parts);projected=module_parts(name)
    check('supported name '+str([len(parts),len(parts[0].encode())]),projected==parts and P['module_name'](projected,'supported')=='.'.join(parts))
for index,name in enumerate([('anonymous',),('num',('anonymous',),0),('str',('num',('anonymous',),4),'Leaf'),
 named(['a']*129),named(['a'*256]),named(['é'*128]),named(['']),named(['.']),named(['..']),named(['with.dot']),named(['with/slash']),named(['with\\slash']),named(['zero\x00byte'])]):
    try:module_parts(name)
    except ValueError:check('unsupported name refused '+str(index),True)
    else:raise AssertionError('unsupported name accepted '+str(index))

boundary=from_module_data({'isModule':True,'imports':[first]*16384})
check('16384 import boundary accepted',len(P['header'](boundary,'at bound')[1])==16384)
try:from_module_data({'isModule':True,'imports':[first]*16385})
except ValueError:check('16385 import boundary refused',True)
else:raise AssertionError('header import bound omitted')

text=SOURCE.read_text()
without_comments=re.sub(r'/\-.*?\-/','',text,flags=re.S)
check('no proof admission or runtime operations',not re.search(r'\b(sorry|admit|axiom|unsafe|partial|native_decide)\b|\bIO\.|#eval|^\s*import\b',without_comments,re.M))
check('supplier-facing input is typed ModuleData',bool(re.search(r'def fromModuleData \(value : _root_\.Lean\.ModuleData\) : Except String _root_\.Lean\.Json :=\s*headerJson \(project value\)',text)))
check('projection directly selects complete imports', '⟨value.isModule, projectImports value.imports.toList⟩'in text)
check('names remain structural in typed view','module : _root_.Lean.Name'in text and 'moduleParts value.module'in text)
theorems=re.findall(r'^theorem ([a-zA-Z0-9_]+)',text,re.M)
check('all declared proofs present',len(theorems)==20)
record={'schema':'native_explicit_moduledata_header_source_model_checks_v2','recorded_utc':datetime.now(timezone.utc).isoformat(),
 'source_sha256':hashlib.sha256(SOURCE.read_bytes()).hexdigest(),'provider_validator_sha256':hashlib.sha256(PROVIDER.read_bytes()).hexdigest(),
 'checks':checks,'check_count':len(checks),'lean_theorem_declarations':theorems,'lean_theorems_checked':False,
 'scope':'Python semantic mirror checked against unchanged supplied-header validator plus finite source-text checks; no Lean execution',
 'compiler_executed':False,'actual_ModuleData_decoded':False,'actual_provider_authenticated':False,'proof_acceptance':False,'full_port_complete':False}
suffix=sys.argv[1];assert suffix.isalnum()
with(H/('model-checks-'+suffix+'.json')).open('x')as out:json.dump(record,out,sort_keys=True,indent=2);out.write('\n')
print(json.dumps({'checks':len(checks),'source':record['source_sha256'],'declared_uncompiled_theorems':len(theorems),'actual_ModuleData_decoded':False,'full_port_complete':False},sort_keys=True))
