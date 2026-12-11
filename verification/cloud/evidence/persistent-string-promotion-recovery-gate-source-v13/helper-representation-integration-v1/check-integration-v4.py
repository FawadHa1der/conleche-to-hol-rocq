"""Owned pure source/interface fixtures; no production provider or payload execution."""
import ast,copy,hashlib,json,pathlib,runpy,sys,types
H=pathlib.Path(__file__).parent
BASE=H.parent/'routes/recovery_operational_v13.draft03.py'
checks=[]
def check(name,ok):
    if not ok:raise ValueError(name)
    checks.append(name)
def reject(name,fn):
    try:fn()
    except (ValueError,KeyError,TypeError,AssertionError):checks.append(name);return
    raise ValueError('fixture unexpectedly accepted: '+name)
def defs(source):return {n.name:ast.get_source_segment(source,n)for n in ast.parse(source).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def assignments(source):return [ast.dump(n,include_attributes=False)for n in ast.parse(source).body if isinstance(n,(ast.Assign,ast.AnnAssign))]
def select(source,names,ns):
    nodes=[n for n in ast.parse(source).body if isinstance(n,ast.FunctionDef)and n.name in names]
    check('exact selected pure definitions '+','.join(sorted(names)),{n.name for n in nodes}==set(names))
    exec(compile(ast.Module(body=nodes,type_ignores=[]),'<owned-pure-integration-fixture>','exec'),ns)

def main():
    gen=runpy.run_path(str(H/'build-helper-v3.py'))
    base=BASE.read_text();check('frozen baseline digest',hashlib.sha256(base.encode()).hexdigest()==gen['BASE_SHA'])
    refs={k:{'path':str(H.parent)+'/fictional-source-only/'+k,'sha256':'0'*64}for k in ('provider','policy','verifier')}
    source,changed=gen['generate'](base,refs)
    namespace={'__name__':'_held_generated_source_fixture'}
    exec(compile(source,'<held-generated-helper-source>','exec'),namespace)
    check('generated pure module loads with real inherited globals',namespace['V13_HOL_GUARD_PEER']['path'].startswith(namespace['CLOUD']+'/'))
    old,new=defs(base),defs(source)
    check('exact seven definition deltas',set(changed)=={'bundle_checks','later_history','validate','v13_failed_job_controls','v13_generation7_collected_pair','v13_generation7_preservation_receipt','v13_generation7_template_argv'})
    check('all 52 other definitions byte-identical',sum(old[k]==new[k]for k in old)==52)
    check('all inherited assignments AST-identical',assignments(source)[:len(assignments(base))]==assignments(base))
    check('exact physical Inputs class preserved',hashlib.sha256(new['Inputs'].encode()).hexdigest()=='33c911be02b81f3fddd44e2e378bdeb5d30ad7778895519ce99a401b48804f23')
    check('generic historical map unchanged',old['v10_historical_checked_map']==new['v10_historical_checked_map'])
    check('no generic whole witness API',all(x not in source for x in ('provider.whole_file(','.open_historical_map(')))
    check('existing module accesses unchanged', all(token in new['bundle_checks'] for token in ("modules['post']","modules['peer']","modules['capture']")))
    for n in ast.walk(ast.parse(source)):
        if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id in ('bundle_checks','later_history','v13_failed_job_controls','v13_generation7_template_argv','v13_generation7_collected_pair','v13_generation7_preservation_receipt'):
            check('explicit provider call '+n.func.id,any(k.arg=='representation_provider'for k in n.keywords))
    reject('missing provider descriptor refuses',lambda:gen['generate'](base,{'provider':refs['provider']}))
    bad=copy.deepcopy(refs);bad['provider']['sha256']=None
    reject('pending null descriptor refuses',lambda:gen['generate'](base,bad))
    bad=copy.deepcopy(refs);bad['provider']['path']='/tmp/unscoped-source.py'
    reject('unscoped descriptor refuses',lambda:gen['generate'](base,bad))
    reject('baseline mismatch refuses',lambda:gen['generate'](base+'\n',refs))
    # Real selected dispatcher with tiny fictional scoped digests and physical bytes.
    seen=[];scope_seen=[]
    class Scope:
        represented_refs={'/fixture/historical.vo':'a'*64}
        def file(self,path,sha):
            if path not in self.represented_refs or self.represented_refs[path]!=sha or path in scope_seen:raise ValueError('digest scope mismatch')
            scope_seen.append(path);return sha
        def finish(self):
            if set(scope_seen)!=set(self.represented_refs):raise ValueError('scope coverage')
            return {'complete':True}
    class Provider:
        def open_g7_map(self,tag,ref,pins):
            if tag!='fixture.closed' or ref!={'path':'/fixture/source.json','sha256':'c'*64}or pins!={'/fixture/historical.vo':'a'*64,'/fixture/current.v':'b'*64}:raise ValueError('full map authority')
            return Scope()
    ns={'v10_historical_checked_map':lambda inputs,pins,legacy,history:seen.append(pins)}
    select(source,{'v13_representation_checked_map'},ns)
    args=(object(),{'/fixture/historical.vo':'a'*64,'/fixture/current.v':'b'*64},{},{},Provider(),'fixture.closed',{'path':'/fixture/source.json','sha256':'c'*64})
    check('closed map finishes exact represented coverage',ns['v13_representation_checked_map'](*args)=={'complete':True})
    check('only nonrepresented path reaches physical historical function',seen==[{'/fixture/current.v':'b'*64}])
    check('represented digest visited once',scope_seen==['/fixture/historical.vo'])
    for name,index,value in [('wrong tag',5,'fixture.other'),('wrong source',6,{'path':'/fixture/source.json','sha256':'d'*64}),('missing represented pair',1,{'/fixture/current.v':'b'*64}),('changed current hash',1,{'/fixture/historical.vo':'a'*64,'/fixture/current.v':'d'*64})]:
        bad=list(args);bad[index]=value
        reject('closed dispatcher refuses '+name,lambda bad=bad:ns['v13_representation_checked_map'](*bad))
    # Pure selected validate has an explicit single-owner handoff in both paths.
    validate=next(n for n in ast.parse(source).body if isinstance(n,ast.FunctionDef)and n.name=='validate')
    check('validate optional provider keyword only',len(validate.args.kwonlyargs)==1 and validate.args.kwonlyargs[0].arg=='representation_provider'and isinstance(validate.args.kw_defaults[0],ast.Constant)and validate.args.kw_defaults[0].value is None)
    check('factory same map before provider return',new['new_representation_provider'].count('assert_same_physical_map(inputs.pins,inputs.buffers)')==1)
    check('factory rejects repeated owner construction',"need(not hasattr(inputs,'_v13_representation_factory_started')"in new['new_representation_provider'])
    check('factory marks attempt before compiling provider',new['new_representation_provider'].index('inputs._v13_representation_factory_started=True')<new['new_representation_provider'].index('exec(compile(source'))
    check('existing provider branch validates exact physical map',new['validate'].count('representation_provider.assert_same_physical_map(inputs.pins,inputs.buffers)')==1)
    check('existing provider phase follows materializer.prepare',"representation_phase='materializer.validate'"in new['validate'])
    check('fresh guard starts only guard.validate',"representation_phase='guard.validate'"in new['validate'])
    check('summary comes only from finished phase',"historical_representation=representation_provider.finish_phase()"in new['validate'])
    check('fixed post logical count retains omitted whole',"==len(captured)+1"in new['bundle_checks']and"+V13_HOL_FAILED_WHOLE_BYTES"in new['bundle_checks'])
    check('exact old result equality preserved',"need(same(checked,result),'complete actual post-validator result differs')"in new['bundle_checks'])
    check('fixed post called with complete logical map',"fixed_post_replay(capsule,physical_captured,logical_captured)"in new['bundle_checks'])
    check('only exact guard map scope wraps frozen guard call',"open_whole_map('helper.bundle_checks.guard_validate_peer'"in new['bundle_checks']and"guard['validate_recovery'](whole_scope.reader(inputs)"in new['bundle_checks'])
    tags={n.value for n in ast.walk(ast.parse(source))if isinstance(n,ast.Constant)and isinstance(n.value,str)and(n.value.startswith('archive87576.')or n.value.startswith('failed48634.'))}
    check('exact seven G7 tags',tags=={'failed48634.declared_inputs','failed48634.declared_raw','archive87576.source_root_checked','archive87576.source_peer_checked','archive87576.root_actual_checked','archive87576.expected_inputs','failed48634.final_peer_checked'})
    report={'schema':'promotion_v13_historical_helper_pure_interface_checks_v1','checks':checks,'checks_passed':len(checks),'generator':{'path':str(H/'build-helper-v3.py'),'sha256':hashlib.sha256((H/'build-helper-v3.py').read_bytes()).hexdigest()},'baseline':{'path':str(BASE),'sha256':hashlib.sha256(base.encode()).hexdigest()},'scope':'Pure generated-source conservation and selected dispatcher fixtures with fictional provider/bytes; final concrete source pins and full-provider execution not tested here.','candidate_written':False,'payload_bytes_read_or_hashed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
    out=H/'pure-interface-checks-v3.json'
    with out.open('x')as f:json.dump(report,f,sort_keys=True,indent=2);f.write('\n')
    print(json.dumps({'checks_passed':len(checks),'report_sha256':hashlib.sha256(out.read_bytes()).hexdigest(),'runtime_invoked':False},sort_keys=True))
if __name__=='__main__':main()
