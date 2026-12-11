"""Inert source generator. No request issuance, payload read, capture, gate or review execution."""
import argparse,ast,copy,difflib,hashlib,json,re,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
HERE=E/'persistent-string-promotion-gate-materialization-root-post-source-v7'/'revision2'
OLD=E/'persistent-string-promotion-gate-materialization-root-launch-v6'
OUT=E/'persistent-string-promotion-gate-materialization-root-launch-v7'
H=E/'persistent-string-promotion-gate-materialization-source-v4'
BASELINES={
    'review-writer.py':'7c8115a46629987a984115b980b5b05fd27e707929825efb071e15c9f55e41d0',
    'issue-request.py':'e854952a3bd9a894094eae69a5564e8bce5d011faf04e7701aeb9a3bf4ad0baf',
    'build-post-request.py':'ae21b55b31079659b342720e1c593550bff3bee6d48585a6b9bc062ab4c33464',
    'post-command-template.json':'5557aa30a2b1a329a926f0fce73a3f22883457a0be5f83077880404867893cf5',
}
FRAGMENT_SHA='768cba84ccec3d95317ccc03767e732dda4eea4df47338b71af16c9ec884e401'
MIGRATION=(E/'persistent-string-promotion-recovery-gate-source-v12/source_migration.py','520c1f0bd857c175ce05ad1edb3e0018a0fdda50c9745643e4525d815a9fa9b0')
PATHS={
    'writer':H/'materialize.py',
    'writer_review':C/'persistent-string-promotion-gate-materialization-root-source-review-v4.json',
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
    need(value['schema']=='persistent_string_promotion_v7_root_post_source_parameters_v1'and all(value[k]is False for k in FALSE),'inert parameter schema/flags')
    rows=value['descriptors'];need(type(rows)is dict and set(rows)==set(PATHS),'exact descriptor slots')
    result={}
    for key in keys:
        row=rows[key];need(type(row)is dict and set(row)=={'path','sha256'},'completed descriptor '+key)
        need(row['path']==str(PATHS[key])and type(row['sha256'])is str and re.fullmatch('[0-9a-f]{64}',row['sha256'])is not None,'fixed completed descriptor '+key)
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
    need(ast.dump(nd['current_base'])==ast.dump(ast.parse(fragment).body[0]),'exact current-plan fragment')
    for key in od:
        if key=='inventory_and_journals':
            prior=ast.get_source_segment(old,od[key]);after=ast.get_source_segment(new,nd[key]);need(after==replace_once(prior,'0<len(pins)<=8192','0<len(pins)<=16384'),'exact count-only inventory change')
        elif key!='current_base':need(ast.dump(od[key])==ast.dump(nd[key]),'unchanged definition '+key)
    old_tree,new_tree=ast.parse(old),ast.parse(new)
    def projection(tree):
        result=[]
        for node in tree.body:
            if isinstance(node,ast.FunctionDef)and node.name in ('current_base','inventory_and_journals'):continue
            if isinstance(node,ast.Assign)and len(node.targets)==1 and isinstance(node.targets[0],ast.Name)and node.targets[0].id in replacements:continue
            result.append(ast.dump(node))
        return result
    need(projection(old_tree)==projection(new_tree),'all other module syntax unchanged')
def render_post(value,baselines,fragment):
    refs=parameters(value,('writer','writer_review','command','guard_command','terminal'))
    p=lambda key:repr(refs[key]['sha256'])
    changes={
        'H':"E/'persistent-string-promotion-gate-materialization-source-v4'",
        'SELF':"E/'persistent-string-promotion-gate-materialization-root-launch-v7/review-writer.py'",
        'OUT':"E/'persistent-string-promotion-gate-materialization-root-post-v7'",
        'ACCEPTANCE':"C/'persistent-string-promotion-gate-materialization-root-actual-acceptance-v7.json'",
        'COLLECTION':"E/'persistent-string-promotion-gate-materialization-root-launch-v7/tool-terminal-collection.json'",
        'WRITER':"(H/'materialize.py',"+p('writer')+")",
        'WRITER_REVIEW':"(C/'persistent-string-promotion-gate-materialization-root-source-review-v4.json',"+p('writer_review')+")",
        'COMMAND':"(H/'command-template.json',"+p('command')+")",
        'GUARD_COMMAND':"(H/'guard-command-template.json',"+p('guard_command')+")",
        'TERMINAL':"(H/'terminal-collection-contract.json',"+p('terminal')+")",
    }
    old=baselines['review-writer.py'].decode();new=replace_globals(old,changes);new=replace_definition(new,'current_base',fragment)
    new=replace_once(new,'0<len(pins)<=8192','0<len(pins)<=16384')
    conserve_post(old,new,fragment,changes);compile(new,'<inert post source>','exec',dont_inherit=True,optimize=0)
    helper_sha=digest(new.encode());template=json.loads(baselines['post-command-template.json'])
    argv=template['argv'];need(len(argv)==10 and argv[5]==str(OLD/'review-writer.py')and argv[6]==argv[7]==BASELINES['review-writer.py']and argv[-2:]==[None,None],'old exact 10-argument post template')
    argv[5:8]=[str(OUT/'review-writer.py'),helper_sha,helper_sha];template_raw=encode(template);template_sha=digest(template_raw)
    old_builder=baselines['build-post-request.py'].decode();builder=old_builder
    for old_value,new_value,count in (
        ('persistent-string-promotion-gate-materialization-root-launch-v6','persistent-string-promotion-gate-materialization-root-launch-v7',3),
        ('persistent-string-promotion-gate-materialization-root-post-root-source-review-v6.json','persistent-string-promotion-gate-materialization-root-post-root-source-review-v7.json',1),
        ('persistent-string-promotion-gate-materialization-root-request-v6.json','persistent-string-promotion-gate-materialization-root-request-v7.json',1),
        (BASELINES['review-writer.py'],helper_sha,1),
        (BASELINES['post-command-template.json'],template_sha,2),
    ):
        need(builder.count(old_value)==count,'fixed builder literal count '+old_value);builder=builder.replace(old_value,new_value)
    compile(builder,'<inert post request builder>','exec',dont_inherit=True,optimize=0)
    files={'review-writer.py':new.encode(),'post-command-template.json':template_raw,'build-post-request.py':builder.encode()}
    report={'schema':'persistent_string_promotion_v7_root_post_source_conservation_v1','baseline':descriptor(OLD/'review-writer.py',BASELINES['review-writer.py']),'migration':descriptor(*MIGRATION),'current_base_fragment':descriptor(HERE/'current_base.py',FRAGMENT_SHA),'changed_module_assignments':sorted(changes),'changed_definitions':['current_base','inventory_and_journals'],'unchanged_definitions':sorted(set(definitions(old))-{'current_base','inventory_and_journals'}),'post_template_only_argv_5_6_7_changed':True,'exact_same_source_loader_and_two_late_arguments':True,'all_other_post_module_AST_unchanged':True,'files':{str(OUT/name):digest(raw)for name,raw in files.items()},**FALSE}
    return files,report
def render_issue(value,baselines):
    refs=parameters(value,('root_request','command','writer_review','preparation_acceptance'))
    old=baselines['issue-request.py'].decode();new=old
    substitutions=(
        ('expected_count<=8190','expected_count<=16382',1),
        ('persistent-string-promotion-gate-materialization-source-v3','persistent-string-promotion-gate-materialization-source-v4',1),
        ('persistent-string-promotion-gate-materialization-root-launch-v6','persistent-string-promotion-gate-materialization-root-launch-v7',1),
        ('persistent-string-promotion-gate-materialization-root-source-review-v3.json','persistent-string-promotion-gate-materialization-root-source-review-v4.json',1),
        ('persistent-string-promotion-final-boundary-review-root-capsule-v6.json','persistent-string-promotion-final-boundary-review-root-capsule-v7.json',1),
        ('persistent-string-promotion-final-boundary-review-v6/','persistent-string-promotion-final-boundary-review-v7/',1),
        ('persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json','persistent-string-promotion-boundary-preparation-root-actual-acceptance-v7.json',1),
        ('persistent-string-promotion-final-boundary-review-root-actual-acceptance-v6.json','persistent-string-promotion-final-boundary-review-root-actual-acceptance-v7.json',1),
        ('persistent-string-promotion-gate-materialization-v6','persistent-string-promotion-gate-materialization-v7',1),
        ('persistent-string-promotion-boundary-bindings-v6/','persistent-string-promotion-boundary-bindings-v7/',1),
        ('persistent-string-promotion-gate-materialization-root-request-v6.json','persistent-string-promotion-gate-materialization-root-request-v7.json',2),
        ('d8bb7531395581960ea97b1a324726fbe2f8263c56c74b45ac696bc8cc58edd8',refs['root_request']['sha256'],1),
        ('3ac795447c10d793d7cc78cce2856b572f9ed08441202592a636174edc04019a',refs['command']['sha256'],1),
        ('8ade21c4ce0a0ca1e388a380dfdfb094e5630a64fcfe6acd125deddac2117157',refs['writer_review']['sha256'],1),
        ('b0855bf10f00e5787264921cbf4f040e18da320ae973ebc09008d8621c3b449a',refs['preparation_acceptance']['sha256'],1),
    )
    for old_value,new_value,count in substitutions:
        need(new.count(old_value)==count,'fixed issue literal count '+old_value);new=new.replace(old_value,new_value)
    compile(new,'<inert request issue source>','exec',dont_inherit=True,optimize=0)
    od,nd=definitions(old),definitions(new);need(set(od)==set(nd)and all(ast.dump(od[k])==ast.dump(nd[k])for k in od),'all issue definitions unchanged')
    return {'issue-request.py':new.encode()},{'schema':'persistent_string_promotion_v7_root_writer_issue_source_conservation_v1','baseline':descriptor(OLD/'issue-request.py',BASELINES['issue-request.py']),'literal_substitutions':[{'old':a,'new':b,'count':c}for a,b,c in substitutions],'unchanged_definitions':sorted(od),'files':{str(OUT/'issue-request.py'):digest(new.encode())},**FALSE}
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
