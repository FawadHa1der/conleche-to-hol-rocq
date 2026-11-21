(* Parameter counts come from the executed container query at the leaf,
   including empty containers, rather than the permissive group guard. *)
open Con_leche;;
open Source_positivity_tree;;
open Source_positivity_derivation;;
open Source_positivity_node_structure;;
open Source_positivity_node_frames;;
open Source_positivity_certified_forest;;
let SOURCE_POS_CONTAINER_KEY = new_definition
 `source_posContainerKey ctx t <=> ?cs.
   source_nestContainer ctx(source_keyName(source_posKey t))=
    SOME(LENGTH(source_keyArgs(source_posKey t)),cs)`;;
let SOURCE_POS_DERIV_CONTAINER_KEYS = prove
 (`!r env ctx j ts. source_posDeriv r env ctx j ts ==>
   ALL(source_posContainerKey ctx)(source_posForest ts)`,
  MATCH_MP_TAC SOURCE_POS_DERIV_INDUCT THEN
  REWRITE_TAC[SOURCE_POS_FOREST_APPEND;SOURCE_POS_NODES;APPEND_NIL;ALL;ALL_APPEND;
   SOURCE_POS_CONTAINER_KEY;SOURCE_POS_KEY;SOURCE_KEYNAME;SOURCE_KEYARGS] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[SOURCE_TAKE_LENGTH_EQ;LE_ADD] THEN ASM_MESON_TAC[]);;
let SOURCE_POS_SEED_CONTAINER_KEYS = prove
 (`!r env ctx t cs.
   source_posNodeFrame r env ctx t /\
   source_nestContainer ctx(source_keyName(source_posKey t))=
    SOME(LENGTH(source_keyArgs(source_posKey t)),cs) ==>
   ALL(source_posContainerKey ctx)(source_posForest[t])`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `t:source_pos_tree`(CONJUNCT1(cases "source_pos_tree"))) THEN
  REWRITE_TAC[SOURCE_POS_NODES;APPEND_NIL;ALL;
   SOURCE_POS_NODE_FRAME;SOURCE_POS_KIDS;SOURCE_POS_ANC;SOURCE_POS_KEY;SOURCE_POS_GROUP] THEN
  STRIP_TAC THEN REWRITE_TAC[SOURCE_POS_CONTAINER_KEY;SOURCE_POS_KEY] THEN
  ASM_MESON_TAC[SOURCE_POS_DERIV_CONTAINER_KEYS;SOURCE_POS_CONTAINER_KEY]);;
let source_positivity_node_container_keys_theorems=[
 "SOURCE_POS_DERIV_CONTAINER_KEYS",SOURCE_POS_DERIV_CONTAINER_KEYS;
 "SOURCE_POS_SEED_CONTAINER_KEYS",SOURCE_POS_SEED_CONTAINER_KEYS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY NODE CONTAINER KEYS VERIFIED] %s\n%!" name)source_positivity_node_container_keys_theorems;;
