"""Check exact generated post source against reviewed recipe; never invoke runtime entrypoints."""
import ast,hashlib,json
from pathlib import Path
H=Path(__file__).resolve().parent
g={'__name__':'_root_post_recipe_source','__file__':str(H/'build-source.py')}
exec(compile((H/'build-source.py').read_bytes(),str(H/'build-source.py'),'exec',dont_inherit=True,optimize=0),g)
checks=[];checked={}
def check(value,label):
    if not value:raise AssertionError(label)
    checks.append(label)
def raw(path,digest=None):
    path=Path(path);b=path.read_bytes();d=hashlib.sha256(b).hexdigest();check(digest is None or d==digest,'exact finite source metadata '+str(path));checked[str(path)]=d;return b
params=json.loads(raw(H/'parameters.post-resolved.json'))
refs=g['parameters'](params,('writer','writer_review','command','guard_command','terminal'))
check(refs['writer_review']['sha256']=='8ade21c4ce0a0ca1e388a380dfdfb094e5630a64fcfe6acd125deddac2117157','exact root writer V3 clearance')
baselines={name:raw(g['OLD']/name,d)for name,d in g['BASELINES'].items()}
fragment=raw(H/'current_base.py',g['FRAGMENT_SHA']).decode();raw(*g['MIGRATION'])
expected,report=g['render_post'](params,baselines,fragment)
for name,b in expected.items():check(raw(g['OUT']/name)==b,'concrete file equals exact reviewed recipe render '+name)
actual_report=json.loads(raw(g['OUT']/'post-source-conservation.json','a6d9b2e348395a3cce93097f2587e3d88077cb382718da2afafba80184ad80ef'))
check(all(actual_report[k]==v for k,v in report.items()),'concrete source conservation equals generator projection')
for key,value in actual_report['source_descriptors'].items():raw(value['path'],value['sha256'])
new=expected['review-writer.py'];ns={'__name__':'_root_post_candidate_source_only','__file__':str(g['OUT']/'review-writer.py')}
check(all(isinstance(node,(ast.Expr,ast.Import,ast.ImportFrom,ast.Assign,ast.FunctionDef,ast.ClassDef,ast.If))for node in ast.parse(new).body),'source module only imports constants definitions and guarded main')
exec(compile(new,str(g['OUT']/'review-writer.py'),'exec',dont_inherit=True,optimize=0),ns)
for key in ('WRITER','WRITER_REVIEW','POST','COMMAND','GUARD_COMMAND','TERMINAL'):raw(*ns[key])
check(ns['SELF']==g['OUT']/'review-writer.py'and ns['COLLECTION']==g['OUT']/'tool-terminal-collection.json','new exact source and collection paths')
check(ns['OUT']==g['E']/'persistent-string-promotion-gate-materialization-root-post-v6'and ns['ACCEPTANCE']==g['C']/'persistent-string-promotion-gate-materialization-root-actual-acceptance-v6.json','new exact post output and actual acceptance paths')
root=json.loads(raw(*ns['WRITER_REVIEW']));check(root['issuer']=='root'and root['source_review_passed']is True and root['blocking_findings']==[],'actual root writer source clearance is passed')
check(root['checked_files'][str(ns['WRITER'][0])]==ns['WRITER'][1],'root clearance binds exact actual writer source')
command=json.loads(raw(*ns['COMMAND']));writer_argv=command['argv'];check(len(writer_argv)==9 and writer_argv[5]==str(ns['WRITER'][0])and writer_argv[6]==writer_argv[7]==ns['WRITER'][1]and writer_argv[-1]is None,'real writer command exact source handoff and late request digest')
guard=json.loads(raw(*ns['GUARD_COMMAND']));ga=guard['argv'];check(len(ga)==9 and ga[5]==str(g['E']/'run-persistent-string-promotion-guard-v11.py')and ga[6]=='582ff6cf0e2640a768235bcdf5d9d195dd2ade43137f37b171c7c50737aa58ea'and ga[7]==str(g['E']/'persistent-string-promotion-boundary-bindings-v6/root-one-shot-gate.json')and ga[8]is None,'real V11 guard command exact source/new gate route')
post=json.loads(expected['post-command-template.json']);pa=post['argv'];check(len(pa)==10 and pa[5]==str(ns['SELF'])and pa[6]==pa[7]==hashlib.sha256(new).hexdigest()and pa[8:]==[None,None],'real post command exact duplicate source digest and two late hashes')
check(pa[4]==writer_argv[4]==ga[4],'post writer and guard exact same checked source loader')
check(ns['MAX_META']==64*2**20 and ns['MAX_META_TOTAL']==256*2**20,'unchanged finite post metadata caps')
check(ns['IDENTITY']==['mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns'],'unchanged complete physical identity including timestamps')
check(params['descriptors']['preparation_acceptance']is None and not(g['OUT']/'issue-request.py').exists(),'issue source remains pending actual capture acceptance')
check(not(g['OUT']/'post-command-request.json').exists()and not(g['OUT']/'tool-terminal-collection.json').exists(),'no actual post command or collection created')
print(json.dumps({'schema':'persistent_string_promotion_v6_root_post_candidate_checks_v1','checks_passed':len(checks),'checks':checks,'checked_files':checked,'source':g['descriptor'](ns['SELF'],hashlib.sha256(new).hexdigest()),'actual_runtime_entrypoints_called':False,**g['FALSE']},sort_keys=True))
