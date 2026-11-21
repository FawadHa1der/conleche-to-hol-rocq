(* The complete leaf provenance identifies an inherited container and
   records the exact parameter count returned by its real query. *)
open Con_leche;;
open Source_positivity_outside_keys;;
open Source_positivity_node_container_keys;;
open Source_positivity_instantiated_derivation;;
open Source_positivity_forest_members;;
open Source_positivity_node_structure;;
open Source_positivity_tree;;
let SOURCE_POS_LEAF_KEY = new_definition
 `source_posLeafKey ctx t <=> source_posOutsideKey ctx t /\ source_posContainerKey ctx t`;;
let SOURCE_POS_DERIV_LEAF_KEYS = prove
 (`!r env ctx j ts. source_posDeriv r env ctx j ts ==> ALL(source_posLeafKey ctx)(source_posForest ts)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ALL(source_posOutsideKey ctx)(source_posForest ts) /\
    ALL(source_posContainerKey ctx)(source_posForest ts)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_POS_DERIV_OUTSIDE_KEYS;SOURCE_POS_DERIV_CONTAINER_KEYS];
    REWRITE_TAC[GSYM ALL_MEM;SOURCE_POS_LEAF_KEY] THEN ASM_MESON_TAC[ALL_MEM]]);;
let SOURCE_POS_SEED_LEAF_KEYS = prove
 (`!r env ctx t. source_posNodeFrame r env ctx t /\ source_posLeafKey ctx t ==>
   ALL(source_posLeafKey ctx)(source_posForest[t])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_POS_LEAF_KEY;SOURCE_POS_CONTAINER_KEY] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_posOutsideKey ctx)(source_posForest[t]) /\
    ALL(source_posContainerKey ctx)(source_posForest[t])` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_POS_SEED_OUTSIDE_KEYS;SOURCE_POS_SEED_CONTAINER_KEYS];
    REWRITE_TAC[GSYM ALL_MEM;SOURCE_POS_LEAF_KEY] THEN ASM_MESON_TAC[ALL_MEM]]);;
let SOURCE_POS_ROOT_LEAF_KEYS = prove
 (`!css r env ctx holes forests.
   ALL2(\cs ts. source_posInstDeriv r env ctx(SourcePosCtors[](source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))
     (source_ctxParams ctx)(source_ctxNames ctx)holes cs)ts)css forests ==>
   ALL(source_posLeafKey ctx)(source_posForest(source_flat forests))`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `forests:(source_pos_tree list)list`(cases "list")) THEN
    REWRITE_TAC[ALL2;SOURCE_FLAT;SOURCE_POS_NODES;ALL];ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "IH") THEN REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `forests:(source_pos_tree list)list`(cases "list")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
   (X_CHOOSE_THEN `ts:source_pos_tree list`(X_CHOOSE_THEN `tss:(source_pos_tree list)list` SUBST1_TAC))) THEN
  REWRITE_TAC[ALL2;SOURCE_FLAT;SOURCE_POS_FOREST_APPEND;ALL_APPEND] THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_POS_INST_DERIV_FORGET;SOURCE_POS_DERIV_LEAF_KEYS];
    REMOVE_THEN "IH"(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`holes:kexpr list`;
     `tss:(source_pos_tree list)list`]) THEN ASM_REWRITE_TAC[]]);;
let SOURCE_POS_SEED_FOREST_LEAF_KEYS = prove
 (`!roots r env ctx. ALL(source_posNodeFrame r env ctx)(source_posForest roots) /\
   ALL(source_posLeafKey ctx)roots ==> ALL(source_posLeafKey ctx)(source_posForest roots)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_POS_NODES;ALL];ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "IH") THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_POS_NODES;ALL_APPEND;ALL] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`h:source_pos_tree`]SOURCE_POS_SEED_LEAF_KEYS) THEN
    ASM_REWRITE_TAC[SOURCE_POS_NODES;APPEND_NIL] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[ALL_MEM;SOURCE_POS_NODE_SELF];
    REMOVE_THEN "IH"(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`]) THEN ASM_REWRITE_TAC[]]);;
let source_positivity_leaf_keys_theorems=[
 "SOURCE_POS_DERIV_LEAF_KEYS",SOURCE_POS_DERIV_LEAF_KEYS;
 "SOURCE_POS_SEED_LEAF_KEYS",SOURCE_POS_SEED_LEAF_KEYS;
 "SOURCE_POS_ROOT_LEAF_KEYS",SOURCE_POS_ROOT_LEAF_KEYS;
 "SOURCE_POS_SEED_FOREST_LEAF_KEYS",SOURCE_POS_SEED_FOREST_LEAF_KEYS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY LEAF KEYS VERIFIED] %s\n%!" name)source_positivity_leaf_keys_theorems;;
