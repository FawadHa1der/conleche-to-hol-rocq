"""Bounded final-source reconstruction only; no provider or proof entrypoints."""
import ast,hashlib,json,pathlib,runpy
H=pathlib.Path(__file__).parent
checks=[];checked={}
def sha(raw):return hashlib.sha256(raw).hexdigest()
def read(path):
    p=pathlib.Path(path);assert p.is_relative_to(H.parent) and not p.is_symlink()and p.stat().st_size<=16*2**20
    raw=p.read_bytes();checked[str(p)]=sha(raw);return raw
def check(name,ok):
    if not ok:raise ValueError(name)
    checks.append(name)
def main():
    params=json.loads(read(H/'parameters.json'))
    for key,value in params.items():check('exact '+key+' source bytes',sha(read(value['path']))==value['sha256'])
    raw=read(H/'recovery_operational_v13.represented.py')
    baseline=read(H.parent/'routes/recovery_operational_v13.draft03.py')
    generator=read(H/'build-helper-v3.py');check('exact generator',sha(generator)=='85736d6c5c4073d8cbb15d158b192b6ab040302cc07caf3b861a7dbd9ca4e6d7')
    ns=runpy.run_path(str(H/'build-helper-v3.py'))
    expected,changed=ns['generate'](baseline.decode(),params)
    check('concrete helper exactly reconstructed',raw==expected.encode())
    old,new=ns['functions'](baseline.decode()),ns['functions'](raw.decode())
    check('seven exact definition changes',len(changed)==7)
    check('all other52 definitions unchanged',sum(old[k]==new[k]for k in old)==52)
    check('two additions only',set(new)-set(old)=={'new_representation_provider','v13_representation_checked_map'})
    check('Inputs unchanged',sha(new['Inputs'].encode())=='33c911be02b81f3fddd44e2e378bdeb5d30ad7778895519ce99a401b48804f23')
    module={ '__name__':'_source_conservation_only'}
    exec(compile(raw,'<final-helper-definition-only>','exec'),module)
    check('concrete provider source globals',module['V13_REPRESENTATION_SOURCES']==params)
    policy=json.loads(read(params['policy']['path']))
    provider_ast=ast.parse(read(params['provider']['path']))
    globals_={n.targets[0].id:ast.literal_eval(n.value)for n in provider_ast.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in ('POLICY_PATH','POLICY_SHA','VERIFIER_SHA')}
    check('provider pins exact policy path/hash',globals_['POLICY_PATH']==params['policy']['path']and globals_['POLICY_SHA']==params['policy']['sha256'])
    check('provider pins exact stream verifier',globals_['VERIFIER_SHA']==params['verifier']['sha256']==policy['G7']['verifier_source']['sha256'])
    check('two whole contexts only',set(policy['whole_map_contexts'])=={'helper.bundle_checks.guard_validate_peer','mat.portable_decoder_job.recipe_inputs'})
    check('guard992 source descriptor exact',policy['whole_map_contexts']['helper.bundle_checks.guard_validate_peer']['source_record']==module['V13_HOL_GUARD_PEER'])
    check('failed whole length exact',policy['whole_representations'][module['V13_HOL_FAILED_WHOLE']['path']]['whole']=={**module['V13_HOL_FAILED_WHOLE'],'bytes':module['V13_HOL_FAILED_WHOLE_BYTES']})
    check('physical caps unchanged',policy['physical_limits']=={'max_files':16384,'max_leaf_bytes':256*2**20,'max_total_bytes':2*2**30})
    check('three source descriptors do not represent a runtime gate',set(params)=={'provider','policy','verifier'})
    report={'schema':'promotion_v13_concrete_historical_helper_source_checks_v1','checks':checks,'checks_passed':len(checks),
      'source':{'path':str(H/'recovery_operational_v13.represented.py'),'sha256':sha(raw)},'checked_files':checked,
      'scope':'Exact concrete source reconstruction and descriptor/interface conservation; no production provider factory, archive decode, native payload, scan, capture, compiler or proof entrypoint.',
      'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
    out=H/'concrete-source-checks.json'
    with out.open('x')as f:json.dump(report,f,sort_keys=True,indent=2);f.write('\n')
    print(json.dumps({'checks_passed':len(checks),'source_sha256':sha(raw),'report_sha256':sha(out.read_bytes())},sort_keys=True))
if __name__=='__main__':main()
