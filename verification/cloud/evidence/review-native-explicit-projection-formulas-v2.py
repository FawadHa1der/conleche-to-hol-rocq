"""Recalculate the complete local projection with an independent symbolic carrier."""
from pathlib import Path
BASE=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/review-native-explicit-projection-source-v1.py')
_entry_name=__name__
__name__='independent_projection_review_library'
exec(compile(BASE.read_bytes(),str(BASE),'exec'),globals())
__name__=_entry_name

@dataclasses.dataclass(frozen=True)
class H:
    n:int
class Algebra:
    def __init__(self,workspace):self.workspace=workspace;self.hashes=[];self.trees=[];self.hids={};self.tids={}
    def intern(self,v,rows,ids):
        k=json.dumps(v,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False)
        if k not in ids:ids[k]=len(rows);rows.append(v)
        return ids[k]
    def h(self,v):return H(self.intern(v,self.hashes,self.hids))
    def const(self,v):require(type(v)is int and 0<=v<2**64,'UInt64 literal');return self.h({'op':'constant_UInt64','hex':format(v,'016x')})
    def mix(self,a,b):require(type(a)is H and type(b)is H,'hash operands');return self.h({'op':'selected_mix64','arguments':[a.n,b.n]})
    def artifact(self,p):return self.h({'op':'selected_file_hash','text':False,'parameter':{'kind':'owned_artifact_bytes','workspace':self.workspace,'canonical_path':p},'actual_bytes':None,'actual_hash':None})
    def tool(self,f):return self.h({'op':'selected_pure_string','parameter':{'kind':'ToolFacts','workspace':self.workspace,'field':f},'actual_value':None,'actual_hash':None})
    def carrier(self):
        algebra=self
        class T:
            def __init__(self,caption,hashed,inputs=()):
                self.caption=caption;self.hash=algebra.const(hashed)if type(hashed)is int else hashed;self.inputs=inputs
                require(type(self.hash)is H and type(inputs)is tuple and all(type(t)is T for t in inputs),'typed symbolic trace')
                self.n=algebra.intern({'caption':caption,'hash_expression':self.hash.n,'ordered_inputs':[t.n for t in inputs]},algebra.trees,algebra.tids)
            def mix(self,t):require(type(t)is T,'owned trace');return T(self.caption,algebra.mix(self.hash,t.hash),self.inputs+(t,))
            def clear(self):return T(self.caption,self.hash)
            def rename(self,c):return T(c,self.hash,self.inputs)
            def serialized_inputs(self):raise ValueError('symbolic only')
        return T

def describe(job):
    k,key,f=job;return k+':'+key[0]+':'+('.'.join(key[1])if type(key[1])in (tuple,list)else key[1])+':'+f
def descriptor_positions(x,at=(),out=None):
    out={}if out is None else out
    if type(x)is dict and x.get('recipe')=='lowercase_16_digit_hex_hash_then_exact_suffix':
        p=x['canonical_path'];require(p not in out,'unique descriptor occurrence');out[p]=list(at)
    elif type(x)is dict:
        for k,v in x.items():descriptor_positions(v,at+(k,),out)
    elif type(x)is list:
        for k,v in enumerate(x):descriptor_positions(v,at+(k,),out)
    return out
def parents(p):return [str(v)for v in Path(p).parents if str(v)not in ('/','.')]

def run_formulas():
    candidate,inputs=pin_candidate()
    bind(BASE,retain=True)
    for p,row in inputs.items():
        if p.endswith(('.lean','.toml','source-inventory.json'))or p.endswith(('_v1.py','_v2.py','_v3.py')):bind(p,row['sha256'],retain=True,old=row)
    design=read(C/'native-explicit-target-workflow-design-v1.json')
    packages={}
    for key,label in [('conleche','con-leche'),('conagua','con-agua'),('kraken','kraken')]:
        inv=strict(BUFFERS[str(C/f'evidence/native-staging-v1/{label}-source-inventory.json')])
        cap=C/('evidence/native-explicit-projection-input-capture-v1'if key=='kraken'else'evidence/native-explicit-header-census-v1')
        packages[key]={'root':'SOURCE/'+('con-agua/.lake/packages/Kraken'if key=='kraken'else label),'inventory':inv,'config':BUFFERS[str(cap/f'sources/{key}/lakefile.toml')],'sources':{n:BUFFERS[str(cap/f'sources/{key}/{n}')]for n in inv if n.endswith('.lean')}}
    front=DAG(read(C/'evidence/native-explicit-projection-indexed-v1/frontier.indexed.json'))
    proj=DAG(read(C/'evidence/native-explicit-projection-indexed-v1/projection.indexed.json'))
    for p in list(BUFFERS):
        if p.endswith('.indexed.json'):del BUFFERS[p]
    binding=read(PACK/'producer-bindings.json');aux=read(PACK/'auxiliary-recipes.json')
    require(binding['source_code_pins']=={n:PINS[str(C/n)]['sha256']for n in ['native_helper_artifact_contract_v2.py','native_helper_context_resolution_v1.py','native_helper_semantics_core_v2.py','native_helper_setup_trace_semantics_v3.py','native_explicit_symbolic_recipes_v1.py']},'binding code pins')
    fws={front.field(n,'workspace'):n for n in front.array(front.get(front.root,'workspaces'))}
    aws={r['workspace']:r for r in aux['workspaces']}
    summaries=[];fixture_results={}
    with pure():
        cat=load('native_helper_artifact_contract_v2',BUFFERS[str(C/'native_helper_artifact_contract_v2.py')])
        context=load('native_helper_context_resolution_v1',BUFFERS[str(C/'native_helper_context_resolution_v1.py')])
        core=load('native_helper_semantics_core_v2',BUFFERS[str(C/'native_helper_semantics_core_v2.py')])
        sem=load('native_helper_setup_trace_semantics_v3',BUFFERS[str(C/'native_helper_setup_trace_semantics_v3.py')])
        symbolic=load('native_explicit_symbolic_recipes_v1',BUFFERS[str(C/'native_explicit_symbolic_recipes_v1.py')])
        fixture_results['author_integer_lift']=symbolic.constant_fixture_checks(core)
        for wn in proj.array(proj.get(proj.root,'workspaces')):
            workspace=proj.field(wn,'workspace');fn=fws[workspace];ax=aws[workspace];keys=['conleche']if workspace=='conleche'else['conagua','kraken']
            supplied={k:packages[k]for k in keys};version=proj.field(wn,'version');roots=proj.field(wn,'hypothetical_roots')
            catalog=cat.Catalog(version,supplied,[]);local={k[1]for k in catalog.modules};catalog.external={n for m in catalog.modules.values()for n in m.imports if n not in local}
            names=design['standalone_ordered_cli_target_vector'if workspace=='conleche'else'nightly_ordered_cli_target_vector']
            targets=[(workspace,'executable'if (workspace,n)in catalog.executables else'library'if (workspace,cat.dotted(n))in catalog.libraries else'module',n)for n in names]
            require(plain(targets)==proj.field(wn,'targets')==front.field(fn,'targets'),'exact target order')
            resolution=context.resolve_contexts(catalog,targets)
            require(resolution==proj.field(wn,'source_contexts')==front.field(fn,'source_contexts'),'full independently recalculated context fixed point')
            cm={tuple(r['key']):r for r in resolution['module_contexts']}
            require(len(cm)==(560 if workspace=='conleche'else 933),'derived contexts')
            profiles=[p for p in resolution['contexts']if [p[k]for k in ('kind','package','library_name')]in [r['context']for r in cm.values()]]
            require(all(not p[k]for p in profiles for k in ('precompileModules','precompileImports','precompileLibrary','needs')),'unsupported profile reached')
            require('ConLeche.Challenge'not in [k[1]for k in cm],'Challenge excluded')
            registry=[]
            oldbranches=front.array(front.get(fn,'hypothetical_registries'))
            for capability,bn in zip((False,True),oldbranches):
                reg=cat.artifact_registry(catalog,targets,{k:capability for k in keys});registry.append(reg)
                rows=[{'path':p,'owner':s.owner,'kind':s.kind,'ext':s.ext,'required':s.required,'target':s.target}for p,s in sorted(reg['artifacts'].items())]
                require(plain(rows)==front.field(bn,'artifacts'),'complete frontier artifact rows')
                require(plain(sorted(reg['jobs']))==front.field(bn,'jobs'),'complete facet jobs')
                reasons=[{'job':j,'reasons':sorted(v)}for j,v in sorted(reg['reasons'].items())]
                require(plain(reasons)==front.field(bn,'reasons'),'all reachability reasons')
            algebra=Algebra(workspace);T=algebra.carrier()
            class Model(sem.Semantics):
                def _bytes(self,p):raise ValueError('no actual bytes')
                def _file_trace(self,k,e):return T(self.artifact_display_path(k,e),algebra.artifact(self.artifact_path(k,e)))
                def _file_descriptor(self,p,e):return {'recipe':'lowercase_16_digit_hex_hash_then_exact_suffix','hash_expression':algebra.artifact(p).n,'suffix':'.'+e if e else'','canonical_path':p}
                def _lean(self):return T({'op':'string_concat','parts':['Lean ',{'parameter':'ToolFacts.version_core','workspace':workspace},', commit ',{'parameter':'ToolFacts.githash','workspace':workspace}]},algebra.tool('githash'))
                def _platform(self):return T({'parameter':'ToolFacts.target','workspace':workspace},algebra.tool('target'))
                def check_setup(self,*a,**kw):raise ValueError('no actual setup')
                def check_trace(self,*a,**kw):raise ValueError('no actual trace')
            with patch.object(core,'Trace',T),patch.object(sem,'Trace',T),patch.object(sem,'ToolFacts',side_effect=deny('ToolFacts')):
                model=Model(version,supplied,targets,roots,artifact_bytes=None,tool_facts=None,capabilities=None)
                require(model._resolution==resolution and model._tool_facts is None and not model._artifact_bytes and model._capabilities is None,'unbound runtime facts')
                setup_nodes=proj.array(proj.get(wn,'source_only_setups'));setups={tuple(proj.field(n,'key')):n for n in setup_nodes}
                fsetup={tuple(front.field(n,'key')):n for n in front.array(front.get(fn,'projected_setups'))}
                for k,m in model.modules.items():
                    ck=(k[0],'.'.join(k[1]));expected={'key':list(ck),'context':list(m.context),'source':m.source,'source_sha256':hashlib.sha256(m.raw).hexdigest(),'source_display_path':model.source_path(k),'setup':model.derive_setup(k)}
                    require(expected==proj.value(setups[ck])==front.value(fsetup[ck]),'full exact setup/source value '+str(ck))
                producers=proj.field(wn,'producers');trees={};dependency_rows={};virtual=[]
                for job in sorted(registry[0]['jobs']):
                    kind,key,facet=job
                    if kind=='library':
                        require(facet=='ir','unsupported library facet');members=[r['key']for r in resolution['module_contexts']if r['context']==['library',key[0],'.'.join(key[1])]]
                        require({(p,tuple(n.split('.')))for p,n in members}==catalog.local_library_modules(key),'virtual library exact local members')
                        virtual.append({'job':plain(job),'kind':'virtual_library_IR_aggregation','own_outputs':[],'own_saved_trace':None,'members':members,'scheduling_order_claimed':False});continue
                    ident=describe(job);row=producers[ident];family={'ir':'module','object':'object','exe':'executable'}[facet];tree=model.derive_trace(family,key);trees[ident]=tree
                    if family=='module':
                        deps=[]
                        for i,imp in enumerate(model.modules[key].header.imports):
                            child=model._local(imp.name);deps.append({'index':i,'kind':'flagged_import','name':list(imp.name),'exported':imp.exported,'meta':imp.meta,'all':imp.all,'local_key':None if child is None else[child[0],'.'.join(child[1])],'local_IR_producer':None if child is None else'module:'+child[0]+':'+'.'.join(child[1])+':ir','external_resolution_required':child is None})
                    elif family=='object':deps=[{'index':0,'kind':'generated_C','canonical_path':model.artifact_path(key,'c'),'producer':'module:'+key[0]+':'+'.'.join(key[1])+':ir'}]
                    else:
                        exe=catalog.executables[key];root=(key[0],core.module_name(exe.get('root',exe['name'])));deps=[{'index':i,'kind':'exported_C_object','key':[k[0],'.'.join(k[1])],'canonical_path':model.artifact_path(k,'c.o.export'),'producer':'module:'+k[0]+':'+'.'.join(k[1])+':object'}for i,k in enumerate((root,)+model._transitive(root))]
                    expected={'job':plain(job),'family':family,'context':None if family=='executable'else list(model.modules[key].context),'ordered_source_dependencies':deps,'trace_root':tree.n,'dependency_hash_expression':tree.hash.n,'actual_depHash':None,'original_formula':'native_helper_setup_trace_semantics_v3.Semantics.derive_trace'}
                    require(expected==row,'complete producer formula '+ident);dependency_rows[ident]=expected
                    mk=tuple(deps[0]['key'])if family=='executable'else(key[0],'.'.join(key[1]));sr=cm[mk]
                    b={'job':plain(job),'effective_context':sr['context'],'source_module_key':list(mk),'source_relative':sr['source'],'source_sha256':sr['sha256'],'all_facet_reachability_reasons':sorted(registry[0]['reasons'][job]),'ordered_dependency_recipe':ident,'input_tree_recipe_root':tree.n,'dependency_hash_expression':tree.hash.n,'source_code_pins_reference':'source_code_pins','actual_source_or_context_observation':False}
                    require(binding['workspaces'][workspace][ident]==b,'complete source/context/reason binding '+ident)
                require(set(producers)==set(dependency_rows)==set(binding['workspaces'][workspace]),'producer membership')
                require(virtual==proj.field(wn,'virtual_aggregation_jobs'),'exact virtual aggregation')
                branches=proj.array(proj.get(wn,'branches'));branch_counts=[];side_counts=[];all_paths=set();artifacts_checked=0
                for bi,(capability,bn,reg)in enumerate(zip((False,True),branches,registry)):
                    variant=copy.copy(model);variant._capabilities=types.MappingProxyType({k:capability for k in keys})
                    recipes={ident:variant.derive_outputs(row['family'],(row['job'][1][0],tuple(row['job'][1][1])if type(row['job'][1][1])is list else row['job'][1][1]))for ident,row in dependency_rows.items()}
                    require(recipes==proj.field(bn,'output_descriptor_recipes'),'all output descriptor formulas')
                    positions={i:descriptor_positions(r)for i,r in recipes.items()};records=[];companions=collections.defaultdict(list)
                    for oldpath,s in sorted(reg['artifacts'].items()):
                        pkg=s.owner[1][0];prefix=packages[pkg]['root'];tail=oldpath[len(prefix):];p=roots[pkg]+tail;ident=describe(s.owner);side=None if s.target is None else roots[pkg]+s.target[len(prefix):]
                        r={'package':pkg,'producer':ident,'job':plain(s.owner),'context':producers[ident]['context'],'facet':s.owner[2],'canonical_path':p,'literal_path':model._display_dirs[pkg]+tail,'kind':s.kind,'extension':s.ext,'required':s.required,'sidecar_target':side,'descriptor_position':positions[ident].get(side or p),'ordered_dependency_recipe':ident,'trace_root':trees[ident].n,'actual_content_hash':None};records.append(r);companions[ident].append(p)
                    require(records==proj.field(bn,'artifact_rows')and dict(companions)==proj.field(bn,'required_companion_sets'),'every output row and companion set')
                    known={r['canonical_path']for r in records};all_paths|=known;branch_counts.append(len(records));artifacts_checked+=len(records)
                    require(len(known)==len(records),'path uniqueness')
                    ah={n['parameter']['canonical_path']:i for i,n in enumerate(algebra.hashes)if n['op']=='selected_file_hash'}
                    sides=[{'path':r['canonical_path'],'target':r['sidecar_target'],'payload_recipe':{'encoding':'ASCII','format':'lowercase_exactly_16_hex_digits_no_newline','hash_expression':ah[r['sidecar_target']]}}for r in records if r['kind']=='hash']
                    require(all(s['target']in known and not s['target'].endswith(('.hash','.trace'))for s in sides),'sidecar targets exact')
                    ab=ax['branches'][bi];require(sides==ab['hash_sidecar_recipes']and len(sides)==ab['hash_sidecar_count'],'every exact sidecar equation');side_counts.append(len(sides))
                    dirs={p for name in known for p in parents(name)}
                    if workspace=='conagua':dirs.update(parents(roots[workspace]+'/_tmp/lake-cache-v2/logs/ConAgua/PLACEHOLDER.json'))
                    require(sorted(dirs)==ab['required_build_output_parent_directories'],'all expected output parent directories')
                require(algebra.hashes==proj.field(proj.get(wn,'recipes'),'hash_nodes')and algebra.trees==proj.field(proj.get(wn,'recipes'),'trace_nodes'),'entire symbolic expression and ordered trace DAG independently reconstructed')
                require(all(n['parameter']['canonical_path']in all_paths and n['actual_bytes']is None and n['actual_hash']is None for n in algebra.hashes if n['op']=='selected_file_hash'),'symbolic artifact parameters registered and unresolved')
                require(all(n['parameter']['field']in ('target','githash')and n['actual_value']is None and n['actual_hash']is None for n in algebra.hashes if n['op']=='selected_pure_string'),'ToolFacts remain symbolic')
                logs=[]
                if workspace=='conagua':
                    for ident,row in producers.items():
                        kind,owner,facet=row['job']
                        if kind=='module'and facet=='ir'and owner[0]=='conagua'and owner[1][0]in ('ConAgua','ConAguaAsm'):
                            logs.append({'producer':ident,'required_even_if_log_empty':True,'path_recipe':{'prefix':roots['conagua']+'/_tmp/lake-cache-v2/logs/ConAgua/','lowercase_16_digit_hex_expression':row['dependency_hash_expression'],'suffix':'.json'},'JSON_payload_recipe':{'module':'/'.join(owner[1])+'.lean','log':{'op':'stable_filter','source':'same_source_derived_nonsynthetic_module_trace.log','keep':'row.level != "trace"','actual_value':None}},'warning_acceptance':False,'actual_harvester_producer_authenticated':False})
                require(logs==ax['warning_store_recipes']and len(logs)==(0 if workspace=='conleche'else 315),'all mandatory warning logs')
                tracked={roots[pkg]+'/'+n:h for pkg in roots for n,h in packages[pkg]['inventory'].items()}
                require(tracked==ax['expected_tracked_source_members']and sorted({p for n in tracked for p in parents(n)})==ax['source_parent_directories'],'exact tracked membership recipes')
                require(sorted({r+t for r in roots.values()for t in ('','/.lake','/.lake/packages','/_tmp')})==ax['reserved_source_model_directories'],'reserved directory recipes')
                summary={'workspace':workspace,'contexts':len(cm),'facet_jobs':len(registry[0]['jobs']),'producers':len(producers),'objects':sum(r['family']=='object'for r in producers.values()),'executables':sum(r['family']=='executable'for r in producers.values()),'artifacts':branch_counts,'sidecars':side_counts,'hash_nodes':len(algebra.hashes),'trace_nodes':len(algebra.trees),'mandatory_logs':len(logs),'nonlocal_names':resolution['nonlocal_import_names'],'tracked_members':len(tracked),'all_effective_artifact_contexts_checked':artifacts_checked}
                summaries.append(summary);print(json.dumps(summary),flush=True)
            del model,variant,algebra,catalog,producers,trees,dependency_rows,records,recipes;front.cache.clear();proj.cache.clear();gc.collect()
        require(not DENIED,'no forbidden operations')
    save('reconstructed-formulas.json',{'schema':'native_explicit_independent_formula_reconstruction_v1','workspaces':summaries,'fixtures':fixture_results,'forbidden_calls':DENIED,'actual_ToolFacts':None,'actual_artifact_bytes':None,'runtime_acceptance':False,'proof_acceptance':False,'full_port_complete':False})
    for p,row in list(PINS.items()):bind(p,row['sha256'],row['bytes'],old=row)
    save('input-pins-after-formulas.json',PINS)
    print(json.dumps({'phase':'complete','inputs_unchanged':len(PINS),'full_port_complete':False}),flush=True)

if __name__=='__main__':run_formulas()
