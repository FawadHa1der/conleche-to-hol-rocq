"""Inert source generator. No request issuance, payload read, capture, gate or review execution."""
import argparse,ast,copy,difflib,hashlib,json,re,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
HERE=E/'persistent-string-promotion-gate-materialization-root-post-source-v8'
OLD=E/'persistent-string-promotion-gate-materialization-root-launch-v7'
OUT=E/'persistent-string-promotion-gate-materialization-root-launch-v8'
H=E/'persistent-string-promotion-gate-materialization-source-v5'
BASELINES={'review-writer.py': '54d21a3f802282a2850104d534ddecd450e2f5c0440035732a8d456443fd536d', 'issue-request.py': '75269522ce5f9bc0c446166577d6a872de998df980a3c49cd3cae28d7e0ae02f', 'build-post-request.py': 'e9a6d6aaccdc2cd5f248c413bb698a7e8ddd6845346452ba72589b0481aaebaa', 'post-command-template.json': 'f6c49ca863797a167d6ee72c85bc070791674478fb5434fdf5980045beb1ec40'}
FRAGMENT_SHA='768cba84ccec3d95317ccc03767e732dda4eea4df47338b71af16c9ec884e401'
MIGRATION=(E/'persistent-string-promotion-recovery-gate-source-v12/source_migration.py','520c1f0bd857c175ce05ad1edb3e0018a0fdda50c9745643e4525d815a9fa9b0')
PATHS={
    'writer':H/'materialize.py',
    'writer_review':C/'persistent-string-promotion-gate-materialization-root-source-review-v5.json',
    'command':H/'command-template.json',
    'guard_command':H/'guard-command-template.json',
    'terminal':H/'terminal-collection-contract.json',
    'root_request':H/'root-request-template.json',
    'preparation_acceptance':C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v7.json',
}
FALSE={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
def need(value,message):
    if not value:raise ValueError(message)
def digest(raw):return hashlib.sha256(raw).hexdigest()
def encode(value):return (json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def descriptor(path,sha):return {'path':str(path),'sha256':sha}
def read_source(path,sha):
    path=Path(path);s=path.lstat()
    need(stat.S_ISREG(s.st_mode)and s.st_nlink==1 and path.resolve(strict=True)==path and 0<s.st_size<=16*2**20,'finite canonical source metadata')
    raw=path.read_bytes();need(digest(raw)==sha,'exact source metadata SHA');return raw
def parameters(value,keys):
    need(type(value)is dict and set(value)=={'schema','descriptors',*FALSE},'exact parameter fields')
    need(value['schema']=='persistent_string_promotion_v8_root_post_source_parameters_v1'and all(value[k]is False for k in FALSE),'inert parameter schema/flags')
    rows=value['descriptors'];need(type(rows)is dict and set(rows)==set(PATHS),'exact descriptor slots')
    result={}
    for key in keys:
        row=rows[key];need(type(row)is dict and set(row)=={'path','sha256'},'completed descriptor '+key)
        need(row['path']==str(PATHS[key])and type(row['sha256'])is str and re.fullmatch('[0-9a-f]{64}',row['sha256'])is not None,'fixed completed descriptor '+key)
        if key=='guard_command':need(row['sha256']=='c2f3f443a146087d39b34ee2dcc17a02c48c9fc30921effd36815870c885ed42','unchanged guard V12 command')
        if key=='preparation_acceptance':need(row['sha256']=='a2634904ebae164578a9bda4dcc2e1233d8fae5b1c33dc98ade8ba56fdcc5db1','unchanged accepted preparation V7')
        result[key]=row
    return result
def replace_once(text,old,new):
    need(text.count(old)==1,'exact one replacement: '+old[:100]);return text.replace(old,new)
def definitions(raw):return {node.name:node for node in ast.parse(raw).body if isinstance(node,(ast.FunctionDef,ast.ClassDef))}
def replace_definition(raw,name,fragment):
    tree=ast.parse(raw);nodes=[n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name==name]
    need(len(nodes)==1,'one replaced definition');node=nodes[0];lines=raw.splitlines(keepends=True)
    return ''.join(lines[:node.lineno-1])+fragment.rstrip()+'\n'+''.join(lines[node.end_lineno:])
def replace_globals(raw,replacements):
    tree=ast.parse(raw);lines=raw.splitlines(keepends=True);edits=[]
    for name,value in replacements.items():
        selected=[n for n in tree.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id==name]
        need(len(selected)==1,'one module assignment '+name);node=selected[0]
        need(node.lineno==node.end_lineno,'single line module assignment '+name)
        edits.append((node.lineno-1,name+'='+value+'\n'))
    for line,value in edits:lines[line]=value
    return ''.join(lines)
def conserve_post(old,new,fragment,replacements):
    od,nd=definitions(old),definitions(new);need(set(od)==set(nd)and len(od)==26,'same 26 post definitions')
    for key in od:need(ast.get_source_segment(old,od[key])==ast.get_source_segment(new,nd[key]),'unchanged definition bytes '+key)
    need(ast.get_source_segment(new,nd['current_base'])==fragment.rstrip(),'unchanged current-plan fragment')
    def projection(text):
        return [ast.dump(n,include_attributes=False)for n in ast.parse(text).body if not(isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in replacements)]
    need(projection(old)==projection(new),'all other module syntax unchanged')
def render_post(value,baselines,fragment):
    refs=parameters(value,('writer','writer_review','command','guard_command','terminal'))
    p=lambda key:repr(refs[key]['sha256'])
    changes={
        'H':"E/'persistent-string-promotion-gate-materialization-source-v5'",
        'SELF':"E/'persistent-string-promotion-gate-materialization-root-launch-v8/review-writer.py'",
        'OUT':"E/'persistent-string-promotion-gate-materialization-root-post-v8'",
        'ACCEPTANCE':"C/'persistent-string-promotion-gate-materialization-root-actual-acceptance-v8.json'",
        'COLLECTION':"E/'persistent-string-promotion-gate-materialization-root-launch-v8/tool-terminal-collection.json'",
        'WRITER':"(H/'materialize.py',"+p('writer')+")",
        'WRITER_REVIEW':"(C/'persistent-string-promotion-gate-materialization-root-source-review-v5.json',"+p('writer_review')+")",
        'COMMAND':"(H/'command-template.json',"+p('command')+")",
        'GUARD_COMMAND':"(H/'guard-command-template.json',"+p('guard_command')+")",
        'TERMINAL':"(H/'terminal-collection-contract.json',"+p('terminal')+")",
    }
    old=baselines['review-writer.py'].decode();new=replace_globals(old,changes)
    conserve_post(old,new,fragment,changes);compile(new,'<inert post source>','exec',dont_inherit=True,optimize=0)
    helper_sha=digest(new.encode());template=json.loads(baselines['post-command-template.json'])
    argv=template['argv'];need(len(argv)==10 and argv[5]==str(OLD/'review-writer.py')and argv[6]==argv[7]==BASELINES['review-writer.py']and argv[-2:]==[None,None],'old exact 10-argument post template')
    argv[5:8]=[str(OUT/'review-writer.py'),helper_sha,helper_sha];template_raw=encode(template);template_sha=digest(template_raw)
    old_builder=baselines['build-post-request.py'].decode();builder=old_builder
    for old_value,new_value,count in (
        ('persistent-string-promotion-gate-materialization-root-launch-v7','persistent-string-promotion-gate-materialization-root-launch-v8',3),
        ('persistent-string-promotion-gate-materialization-root-post-root-source-review-v7.json','persistent-string-promotion-gate-materialization-root-post-root-source-review-v8.json',1),
        ('persistent-string-promotion-gate-materialization-root-request-v7.json','persistent-string-promotion-gate-materialization-root-request-v8.json',1),
        (BASELINES['review-writer.py'],helper_sha,1),
        (BASELINES['post-command-template.json'],template_sha,2),
    ):
        need(builder.count(old_value)==count,'fixed builder literal count '+old_value);builder=builder.replace(old_value,new_value)
    compile(builder,'<inert post request builder>','exec',dont_inherit=True,optimize=0)
    files={'review-writer.py':new.encode(),'post-command-template.json':template_raw,'build-post-request.py':builder.encode()}
    report={'schema':'persistent_string_promotion_v8_root_post_source_conservation_v1','baseline':descriptor(OLD/'review-writer.py',BASELINES['review-writer.py']),'migration':descriptor(*MIGRATION),'current_base_fragment':descriptor(HERE/'current_base.py',FRAGMENT_SHA),'changed_module_assignments':sorted(set(changes)-{'GUARD_COMMAND'}),'changed_definitions':[],'unchanged_definitions':sorted(definitions(old)),'post_template_only_argv_5_6_7_changed':True,'exact_same_source_loader_and_two_late_arguments':True,'all_other_post_module_AST_unchanged':True,'files':{str(OUT/name):digest(raw)for name,raw in files.items()},**FALSE}
    return files,report
def render_issue(value,baselines):
    refs=parameters(value,('root_request','command','writer_review','preparation_acceptance'))
    old=baselines['issue-request.py'].decode();new=old
    substitutions=(
        ('persistent-string-promotion-gate-materialization-source-v4','persistent-string-promotion-gate-materialization-source-v5',1),
        ('persistent-string-promotion-gate-materialization-root-launch-v7','persistent-string-promotion-gate-materialization-root-launch-v8',1),
        ('persistent-string-promotion-gate-materialization-root-source-review-v4.json','persistent-string-promotion-gate-materialization-root-source-review-v5.json',1),
        ('persistent-string-promotion-final-boundary-review-root-capsule-v7.json','persistent-string-promotion-final-boundary-review-root-capsule-v8.json',1),
        ('persistent-string-promotion-final-boundary-review-v7/','persistent-string-promotion-final-boundary-review-v8/',1),
        ('persistent-string-promotion-final-boundary-review-root-actual-acceptance-v7.json','persistent-string-promotion-final-boundary-review-root-actual-acceptance-v8.json',1),
        ('persistent-string-promotion-gate-materialization-v7','persistent-string-promotion-gate-materialization-v8',1),
        ('persistent-string-promotion-gate-materialization-root-request-v7.json','persistent-string-promotion-gate-materialization-root-request-v8.json',2),
        ('43580c65ed0380f72aa769e4ccf51119d1c524cf9c3538cef2773d49eb4a661e',refs['root_request']['sha256'],1),
        ('703b2a40e11be1febab1d9e66078339209122d2ab098375e90162d15c131a603',refs['command']['sha256'],1),
        ('77fa577f7faf91b25215a5a897f5cc7dd82e15392caf75a16920d437c177d8fa',refs['writer_review']['sha256'],1),
    )
    for old_value,new_value,count in substitutions:
        need(new.count(old_value)==count,'fixed issue literal count '+old_value);new=new.replace(old_value,new_value)
    compile(new,'<inert request issue source>','exec',dont_inherit=True,optimize=0)
    od,nd=definitions(old),definitions(new);need(set(od)==set(nd)and all(ast.get_source_segment(old,od[k])==ast.get_source_segment(new,nd[k])for k in od),'all issue definition bytes unchanged')
    need('expected_count<=16382 and expected_bytes<=2*2**30'in new,'unchanged two-slot count and byte cap')
    need('persistent-string-promotion-boundary-bindings-v7/root-one-shot-gate.json'in new and refs['preparation_acceptance']['sha256']in new,'unchanged gate destination and actual preparation acceptance')
    return {'issue-request.py':new.encode()},{'schema':'persistent_string_promotion_v8_root_writer_issue_source_conservation_v1','baseline':descriptor(OLD/'issue-request.py',BASELINES['issue-request.py']),'literal_substitutions':[{'old':a,'new':b,'count':c}for a,b,c in substitutions],'unchanged_definitions':sorted(od),'files':{str(OUT/'issue-request.py'):digest(new.encode())},**FALSE}
def main():
    parser=argparse.ArgumentParser();parser.add_argument('stage',choices=('post','issue'));parser.add_argument('parameters');args=parser.parse_args()
    raw_params=Path(args.parameters).read_bytes();value=json.loads(raw_params)
    keys=('writer','writer_review','command','guard_command','terminal')if args.stage=='post'else('root_request','command','writer_review','preparation_acceptance')
    refs=parameters(value,keys)
    for key,row in refs.items():
        raw=read_source(row['path'],row['sha256'])
        if key=='writer_review':
            review=json.loads(raw);need(review['source_review_passed']is True and review['blocking_findings']==[] and review['proof_acceptance']is review['full_port_complete']is False,'real writer root source clearance')
            if args.stage=='post':need(review['checked_files'].get(refs['writer']['path'])==refs['writer']['sha256'],'writer source in root clearance')
        if key=='preparation_acceptance':
            record=json.loads(raw);need(record['actual_full_preparation_accepted']is True and record['proof_acceptance']is record['full_port_complete']is False,'real root preparation acceptance')
    baselines={name:read_source(OLD/name,sha)for name,sha in BASELINES.items()}
    fragment=read_source(HERE/'current_base.py',FRAGMENT_SHA).decode();read_source(*MIGRATION)
    files,report=render_post(value,baselines,fragment)if args.stage=='post'else render_issue(value,baselines)
    report['parameters']=descriptor(Path(args.parameters).resolve(),digest(raw_params));report['generator']=descriptor(Path(__file__).resolve(),digest(Path(__file__).read_bytes()))
    report['source_descriptors']=refs
    # Source files only. Existing files and every actual request/collection/gate are untouched.
    OUT.mkdir(exist_ok=True)
    writes={**files,args.stage+'-source-conservation.json':encode(report)}
    for name in writes:need(not(OUT/name).exists()and not(OUT/name).is_symlink(),'exclusive source output '+name)
    for name,raw in writes.items():(OUT/name).open('xb').write(raw)
    print(json.dumps({'stage':args.stage,'files':report['files'],'report':descriptor(OUT/(args.stage+'-source-conservation.json'),digest(writes[args.stage+'-source-conservation.json'])),**FALSE},sort_keys=True))
if __name__=='__main__':main()
