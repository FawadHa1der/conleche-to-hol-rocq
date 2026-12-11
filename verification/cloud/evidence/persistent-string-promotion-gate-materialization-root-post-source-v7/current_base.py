def current_base(read,mat,plan,historical):
    """Pinned V10 projection from V12; specialize its one recipe-schema check to V7."""
    migration_ref=mat['ref']('source_migration')
    need(migration_ref==ref(E/'persistent-string-promotion-recovery-gate-source-v12/source_migration.py','520c1f0bd857c175ce05ad1edb3e0018a0fdda50c9745643e4525d815a9fa9b0'),'fixed V12 current-plan source')
    raw=read.raw(migration_ref);tree=ast.parse(raw)
    selected=[node for node in tree.body if isinstance(node,ast.FunctionDef)and node.name=='v10_current_plan']
    need(len(selected)==1,'one exact frozen current-plan function')
    old_schema='persistent_string_promotion_v5_recovery_source_plan_v1'
    schema_nodes=[node for node in ast.walk(selected[0])if isinstance(node,ast.Constant)and node.value==old_schema]
    need(len(schema_nodes)==1,'exact one original V5 schema literal')
    comparisons=[node for node in ast.walk(selected[0])if isinstance(node,ast.Compare)and
                 isinstance(node.left,ast.Subscript)and isinstance(node.left.value,ast.Name)and node.left.value.id=='recipe'and
                 isinstance(node.left.slice,ast.Constant)and node.left.slice.value=='schema'and
                 len(node.ops)==1 and isinstance(node.ops[0],ast.Eq)and len(node.comparators)==1 and
                 node.comparators[0]is schema_nodes[0]]
    need(len(comparisons)==1,'exact recipe schema equality specialization')
    schema_nodes[0].value='persistent_string_promotion_v7_recovery_source_plan_v1'
    namespace={'require':need,'same_json':same}
    exec(compile(ast.fix_missing_locations(ast.Module(body=selected,type_ignores=[])),'<pinned V12 V10 projection with exact V7 schema>','exec',dont_inherit=True,optimize=0),namespace)
    recipe=read.doc(plan['current_recipe'])
    return namespace['v10_current_plan'](historical,plan,recipe)
