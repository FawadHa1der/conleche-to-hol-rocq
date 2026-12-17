"""Static correspondence scheduling. Source only. No archive, prover, invocation or acceptance."""
from explicit import *
import collections
R=H.parent
C=R/'verification/cloud'
LEGACY=C/'hol-anyfuel-row-tag-source-plan-v2.json'
CAT=R/'verification/logs/hol-native-dynamic-knot-restoration-plan-v1.json'
PROP='Source_anyfuel_actual_installed_recursion'
UNITS=['Source_anyfuel_installed_row','Source_anyfuel_fitted_graph_realized','Source_anyfuel_installed_row_tag',PROP]
OLD='Source_anyfuel_container_history_row_tag_representative'
LIT='Source_anyfuel_container_history_actual_recursor_state_literal'
LEAN=Path('/workspace/upstream-con-leche/ConLeche')
PIN='e3fd221f1e43826653e210ff725fb2cc3e0d93f0'
def check_inputs():
    require(sha(LEGACY.read_bytes())=='3998f3018e236af6085d474a65bf5ae45d24643af8f822ddeb6706272d01dada','map')
    require(sha(CAT.read_bytes())=='aee92daa2b854e9c0c8f1218bd8cf7ea224ab9422ffe10e081ee3a03b3cdcdf5','native map')
    require(json.loads((R/'UPSTREAM.lock.json').read_bytes())['con-leche']['commit']==PIN,'pin')
    upstream={'SetModel/GraphRec.lean':'bd0fa160483e11dcd350bc698c2d5da3d529acaf19e80b02196b47b40e3ed5f6',
       'Model/Inductives/GenRecAssembly.lean':'03d11f3dac6b958ae318cd46161f80b8dde52d6e5c6a303a45fea2c8ee328e00',
       'Model/Inductives/ClassRecKit.lean':'aafc0bcef1fa9bab7fb73f938a4306e82f53a19157afd9bff6836c55e19d368a',
       'Model/Inductives/GenRecFinal.lean':'75bc15d53293ee7596998456b2e4c0bf2b6b2a0385d4b2a6b0c7ea9a4fd17c76',
       'Model/Inductives/GenRecRules.lean':'bbe1547a277e7911dec946123c34612c2023037d7dde32fcd54171e0ec71e2d7'}
    for p,digest in upstream.items():require(sha((LEAN/p).read_bytes())==digest,p)
    return upstream
def imports(text):
    t=re.sub(r'\(\*.*?\*\)','',text,flags=re.S)
    body=re.sub(r'\x60[^\x60]*\x60|"(?:[^"\\]|\\.)*"','',t)
    imports=re.findall(r'\bopen\s+(\w+)',body)+re.findall(r'\b([A-Z]\w*)\.[a-zA-Z]',body)
    return list(dict.fromkeys(i for i in imports if i not in {'Printf','List','Array','String','Hashtbl','Option','Format','Int','Char','Bytes','Sys'}))
def order(targets,pre,registry):
    done=set(pre);active=set();order=[]
    def visit(unit):
        if unit in done:return
        require(unit not in active,'cycle '+unit)
        active.add(unit)
        if unit not in registry:
            src=getunit(unit); deps=imports(src)
            registry[unit]={'unit':unit,'dependencies':deps,'source_sha256':sha(src),
                   'location':'draft' if unit in UNITS else 'project','bytes':len(src.encode())}
        for d in registry[unit]['dependencies']:visit(d)
        active.remove(unit)
        done.add(unit)
        order.append(unit)
    for t in targets:visit(t)
    return order
def plan():
    upstream=check_inputs();legacy=json.loads(LEGACY.read_bytes());catalog=json.loads(CAT.read_bytes())
    pre=set(legacy['historical_reference_baseline_units'])
    require(pre==set(catalog['baseline']['historically_accepted_unit_names']),'baseline')
    prior=set(x['unit'] for x in catalog['ordered_units'])
    require(len(prior)==1417,'prior')
    registry={}
    for row in legacy['units']:
        unit=row['unit'];text=(R/row['source']).read_bytes()
        require(sha(text)==row['source_sha256'],unit)
        require(unit not in registry and set(row['conservative_dependencies'])<=pre|registry.keys(),unit+' legacy order')
        registry[unit]=dict(unit=unit,dependencies=row['conservative_dependencies'],
                  source_sha256=sha(text),location='project',bytes=len(text))
    require(len(registry)==2171,'parent rows')
    oldset=set(registry)
    append=order(UNITS,pre|oldset,registry)
    seen=pre|prior
    stages=[]
    for target in ['Source_fitted_graph_kit_clauses','Source_anyfuel_installed_row',
        'Source_anyfuel_fitted_graph_realized',
        'Source_anyfuel_container_history_row_tag_representative',
        'Source_anyfuel_installed_row_tag',
        'Source_anyfuel_fitted_actual_pass_graph_inputs_exact',
        'Source_anyfuel_fitted_actual_pass_graph_induction_from_inputs_exact',
        'Source_anyfuel_container_history_actual_graph_kit_from_inputs_exact',LIT,PROP]:
        new=order([target],seen,registry);seen.update(new)
        stages.append(dict(target=target,additional_units=len(new),new_sources=new,
                           bytes=sum(registry[u]['bytes'] for u in new)))
    exact=order([PROP],pre|prior,registry)
    complete=set(registry)
    for stage in stages:
        counts=collections.Counter()
        nonordinary=[]
        for unit in stage['new_sources']:
            text=getunit(unit)
            body=re.sub(r'\(\*.*?\*\)|\x60[^\x60]*\x60|"(?:[^"\\]|\\.)*"','',text,flags=re.S)
            require(not re.search(r'\b(?:mk_thm|new_axiom|CHEAT_TAC|admit|admitted)\b',body),unit+' trust marker')
            counts.update(re.findall(r'\b(?:new_\w+|define_type|prove|ASSUME)\b',body))
            if re.search(r'\b(?:define_type|new_inductive_definition)\b',body):nonordinary.append(unit)
        stage['lexical_tokens']=dict(counts)
        stage['nonordinary_units']=nonordinary
    return dict(source_only=True,proof_acceptance=False,full_port_complete=False,compiler_executed=False,
        HOL_executed=False,execution_authorization=False,assumes_full_prior_through_1417=True,
        upstream_pin=PIN,upstream_sources=upstream,parent_map_sha256=sha(LEGACY.read_bytes()),
        catalog_sha256=sha(CAT.read_bytes()),parent_entries=len(oldset),parent_catalog_overlap=len(prior&oldset),
        append_count=len(append),append_to_source_map=[registry[u] for u in append],
        combined_map_units=len(oldset)+len(append),combined_catalog_overlap=len(prior&complete),
        excess_outside_parent_and_tail=sorted(complete-(oldset|set(append))),
        excess_staged_vs_exact=sorted(seen-(pre|prior|set(exact))),
        additional_dependencies_of_final=len(exact),
        total_additional_bytes=sum(registry[u]['bytes'] for u in exact),
        stages=stages,
        limits='Conservative lexical dependencies, not an execution recipe. No implicit opens, runtime symbol or theorem validation.')
if __name__=='__main__':
    p=plan()
    print({k:p[k] for k in p if isinstance(p[k],int)})
    for row in p['stages']:print(row['target'],row['additional_units'],row['bytes'])
    print('excess',len(p['excess_staged_vs_exact']),len(p['excess_outside_parent_and_tail']))
    require((HERE/'draft-source-map.json').read_text()==json.dumps(p,indent=2)+'\n','changed source map')
