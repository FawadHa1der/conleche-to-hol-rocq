(* The finite certificate retains every nested group's actual instance
   checks. Together with the recorded base derivation these reconstruct
   the full instantiated derivation, including a selected cached seed. *)
open Con_leche;;
open Source_positivity_derivation;;
open Source_positivity_node_frames;;
open Source_positivity_instantiated_derivation;;
open Source_positivity_tree;;
open Source_positivity_node_structure;;
open Source_positivity_instantiated_certificate;;
open Source_positivity_certified_forest;;
let SOURCE_POS_INST_GUARD = new_recursive_definition source_pos_judgement_RECURSION
 `(!ctx prog dep kb e kind nf.
   source_posInstGuard ctx(SourcePosField prog dep kb e kind nf) <=> T) /\
  (!ctx prog base n j cur ks nds body.
   source_posInstGuard ctx(SourcePosTele prog base n j cur ks nds body) <=> T) /\
  (!ctx prog hi us ds names holes cs.
   source_posInstGuard ctx(SourcePosCtors prog hi us ds names holes cs) <=> T) /\
  (!ctx prog us ds grp. source_posInstGuard ctx(SourcePosFrame prog us ds grp) <=>
   source_posGroupInstances ctx prog us ds grp)`;;
let SOURCE_POS_DERIV_RECONSTRUCT_INST = prove
 (`!r env ctx j ts. source_posDeriv r env ctx j ts ==>
   ALL(source_posInstNode ctx)(source_posForest ts) /\ source_posInstGuard ctx j ==>
   source_posInstDeriv r env ctx j ts`,
  MATCH_MP_TAC SOURCE_POS_DERIV_STRONG_INDUCT THEN
  REWRITE_TAC[SOURCE_POS_INST_GUARD;SOURCE_POS_FOREST_APPEND;SOURCE_POS_NODES;APPEND_NIL;
   ALL;ALL_APPEND;SOURCE_POS_INST_NODE;SOURCE_POS_ANC;SOURCE_POS_KEY;SOURCE_POS_GROUP;
   SOURCE_KEYLEVELS;SOURCE_KEYARGS] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN
  FIRST(List.map(fun th -> fun g -> try MATCH_MP_TAC th g with Failure _ -> MATCH_ACCEPT_TAC th g)
   (CONJUNCTS SOURCE_POS_INST_DERIV_RULES)) THEN ASM_MESON_TAC[]);;
let SOURCE_POS_FOREST_DESCENDANTS = prove
 (`(!t p u. MEM p(source_posNodes t) /\ MEM u(source_posForest(source_posKids p)) ==>
    MEM u(source_posNodes t)) /\
   (!ts p u. MEM p(source_posForest ts) /\ MEM u(source_posForest(source_posKids p)) ==>
    MEM u(source_posForest ts))`,
  MATCH_MP_TAC source_pos_tree_INDUCT THEN
  REWRITE_TAC[SOURCE_POS_NODES;SOURCE_POS_KIDS;MEM;MEM_APPEND] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM SUBST_VAR_TAC) THEN RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_POS_KIDS]) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_POS_CERTIFIED_NODE_INST_FRAME = prove
 (`!r env ctx tbl roots t.
   source_posInstCertifiedForest r env ctx tbl roots /\ MEM t(source_posForest roots) ==>
   source_posInstDeriv r env ctx(SourcePosFrame(source_posAnc t)(source_keyLevels(source_posKey t))
    (source_keyArgs(source_posKey t))(source_posGroup t))(source_posKids t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_POS_INST_CERTIFIED_FOREST;SOURCE_POS_CERTIFIED_FOREST] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
   `SourcePosFrame(source_posAnc t)(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))(source_posGroup t)`;
   `source_posKids t`]SOURCE_POS_DERIV_RECONSTRUCT_INST) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[ALL_MEM;SOURCE_POS_NODE_FRAME];ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [
    REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `u:source_pos_tree` THEN DISCH_TAC THEN
    ASM_MESON_TAC[ALL_MEM;SOURCE_POS_FOREST_DESCENDANTS];
    REWRITE_TAC[SOURCE_POS_INST_GUARD] THEN ASM_MESON_TAC[ALL_MEM;SOURCE_POS_INST_NODE]]);;
let source_positivity_reconstructed_instantiation_theorems=[
 "SOURCE_POS_DERIV_RECONSTRUCT_INST",SOURCE_POS_DERIV_RECONSTRUCT_INST;
 "SOURCE_POS_FOREST_DESCENDANTS",SOURCE_POS_FOREST_DESCENDANTS;
 "SOURCE_POS_CERTIFIED_NODE_INST_FRAME",SOURCE_POS_CERTIFIED_NODE_INST_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY RECONSTRUCTED INSTANTIATION VERIFIED] %s\n%!" name)source_positivity_reconstructed_instantiation_theorems;;
