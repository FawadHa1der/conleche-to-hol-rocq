"""Source text generation only. No operational functions are imported or run."""
from pathlib import Path
import ast, hashlib, json
H=Path(__file__).resolve().parent
C=H.parents[3]
OLD=C/'evidence/persistent-string-promotion-recovery-gate-source-v10'
def raw(path,sha=None):
    value=path.read_bytes()
    if sha is not None:assert hashlib.sha256(value).hexdigest()==sha
    return value.decode()
def save(name,text):
    with(H/name).open('x')as out:out.write(text)
def part(source,name):
    node=next(n for n in ast.parse(source).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))and n.name==name)
    return ast.get_source_segment(source,node)
def replace_part(source,name,new):
    old=part(source,name);assert source.count(old)==1
    return source.replace(old,new)
def defs(source):
    return {n.name:ast.dump(n,include_attributes=False)for n in ast.parse(source).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}

migration=raw(OLD/'source_migration.py','54e6e9cfcd1ad403185e9bf238d5f5e919f1e5712b513945e311672dce9aecd5')
provenance=part(migration,'v10_provenance').replace('def v10_provenance(', 'def _v11_pool_provenance(')
view=part(migration,'V10HistoricalSourceView').replace('class V10HistoricalSourceView:', 'class V11PoolHistoricalSourceView:')
replacements={
 'V10_OLD_SOURCE':'V11_POOL_SOURCE','V10_BEFORE_SOURCE':'V11_POOL_BEFORE',
 'V10_OLD_SHA':'V11_POOL_OLD','V10_FAILED_BUILD_SOURCE':'V11_POOL_FAILED_SOURCE',
 'V10_MANIFEST':'V11_POOL_MANIFEST',
 'persistent_string_promotion_v10_historical_source_provenance_v1':'persistent_string_promotion_v11_pool_historical_source_provenance_v1',
 'persistent_string_promotion_failed_generation_preservation_v4':'persistent_string_promotion_failed_generation_preservation_v5',
 'AguaLArenaPoolCopy0Loop.v':'AguaLArenaPoolCopy0.v',
 '35992':'73700','113':'115','V10 ':'V11 Pool ','failed V4':'failed V5','whole V4':'whole V5',
}
for before,after in replacements.items():
    provenance=provenance.replace(before,after);view=view.replace(before,after)
generated=migration+'\n\n'+raw(H/'migration_additions.py')+'\n\n'+provenance+'\n\n'+view+'\n'
save('source_migration_v11.draft.py',generated)
assert all(defs(generated)[k]==v for k,v in defs(migration).items())

helper=raw(OLD/'recovery_operational_v10.py','424a4e0f78b1c93a16caa74087af226ab4819a2df175763dfd1c9c3ff2ff3685')
successor=helper
mapping=part(helper,'v10_historical_checked_map')
old="        else:\n            inputs.raw({'path': path, 'sha256': sha})"
new="""        elif path == V11_POOL_CHECKED_SOURCE and sha == V11_POOL_CHECKED_OLD:
            provenance = legacy['v11_pool_provenance'](inputs, history)
            retained = ref(provenance['before_source'])
            need(same(retained, {'path': V11_POOL_CHECKED_BEFORE, 'sha256': V11_POOL_CHECKED_OLD}),
                 'exact additional historical Pool path and digest')
            inputs.raw(retained)
        else:
            inputs.raw({'path': path, 'sha256': sha})"""
assert mapping.count(old)==1;mapping=mapping.replace(old,new)
successor=replace_part(successor,'v10_historical_checked_map',mapping)
later=part(helper,'later_history')
old="rc=nat(receipt['exit_code'],'later receipt exit')";assert later.count(old)==1
later=later.replace(old,"rc=v11_receipt_exit(inputs,job,value,receipt)")
old="        for p,h in review['checked_files'].items(): inputs.raw({'path':p,'sha256':h})";assert later.count(old)==1
later=later.replace(old,"        v10_historical_checked_map(inputs,review['checked_files'],legacy,history)")
later=later.replace("    history=inputs.doc(history_ref)","    v11_history_require_activation()\n    history=inputs.doc(history_ref)",1)
successor=replace_part(successor,'later_history',later)
validate=part(helper,'validate');lines=validate.splitlines();lines.insert(1,'    v11_history_require_activation()')
successor=replace_part(successor,'validate','\n'.join(lines))
successor+='\n\n'+raw(H/'history_additions.py')+'\n'
save('recovery_operational_v11.draft.py',successor)
before,after=defs(helper),defs(successor)
changed=[k for k in before if before[k]!=after.get(k)]
assert changed==['v10_historical_checked_map','later_history','validate'],changed
conservation={'schema':'promotion_v11_held_draft_conservation_v1',
 'migration_unchanged':sorted(defs(migration)),
 'migration_added':sorted(set(defs(generated))-set(defs(migration))),
 'helper_changed':changed,'helper_unchanged':[k for k in before if k not in changed],
 'helper_added':sorted(set(after)-set(before)),
 'status':'HELD','production_guard_or_outer_generated':False,
 'actual_generation5_route_implemented':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save('conservation.json',json.dumps(conservation,sort_keys=True,indent=2)+'\n')
print(json.dumps({'migration_sha256':hashlib.sha256(generated.encode()).hexdigest(),
 'helper_sha256':hashlib.sha256(successor.encode()).hexdigest(),'helper_changed':changed,'status':'HELD'},sort_keys=True))
