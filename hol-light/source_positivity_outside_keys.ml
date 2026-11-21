(* Every actual nested leaf is outside the current mutual block. This
   selects inherited constructor records at the former-stage environment. *)
open Con_leche;;
open Source_positivity_tree;;
open Source_positivity_derivation;;
open Source_positivity_node_structure;;
open Source_positivity_node_frames;;
open Source_positivity_frame_datum;;
let SOURCE_POS_OUTSIDE_KEY = new_definition
 `source_posOutsideKey ctx t <=> ~MEM(source_keyName(source_posKey t))(source_ctxNames ctx)`;;
let SOURCE_POS_DERIV_OUTSIDE_KEYS = prove
 (`!r env ctx j ts. source_posDeriv r env ctx j ts ==>
   ALL(source_posOutsideKey ctx)(source_posForest ts)`,
  MATCH_MP_TAC SOURCE_POS_DERIV_INDUCT THEN
  REWRITE_TAC[SOURCE_POS_FOREST_APPEND;SOURCE_POS_NODES;APPEND_NIL;ALL;ALL_APPEND;
   SOURCE_POS_OUTSIDE_KEY;SOURCE_POS_KEY;SOURCE_KEYNAME] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;
let SOURCE_POS_SEED_OUTSIDE_KEYS = prove
 (`!r env ctx t. source_posNodeFrame r env ctx t /\ source_posOutsideKey ctx t ==>
   ALL(source_posOutsideKey ctx)(source_posForest[t])`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `t:source_pos_tree`(CONJUNCT1(cases "source_pos_tree"))) THEN
  REWRITE_TAC[SOURCE_POS_NODES;APPEND_NIL;ALL;SOURCE_POS_NODE_FRAME;
   SOURCE_POS_KIDS;SOURCE_POS_ANC;SOURCE_POS_KEY;SOURCE_POS_GROUP] THEN
  STRIP_TAC THEN ASM_MESON_TAC[SOURCE_POS_DERIV_OUTSIDE_KEYS]);;
let SOURCE_POS_NODE_PRIOR_DATUM = prove
 (`!S env cval blocks current r ctx t.
   source_lfpFormerState S env cval(APPEND blocks[current]) /\ source_ctxFind ctx=Env_find env /\
   source_lfpNames current=source_ctxNames ctx /\ source_posNodeFrame r env ctx t /\ source_posOutsideKey ctx t ==>
   ?D. MEM D blocks /\ source_lfpFormerRecord S D env cval /\
    MEM(source_keyName(source_posKey t))(source_lfpNames D) /\
    (!name. MEM name(MAP FST(source_posGroup t)) <=> MEM name(source_lfpNames D)) /\
    (!name. MEM name(MAP FST(source_posGroup t)) ==>
      source_nthOption(source_lfpNames D)(source_lfpMember D name)=SOME name /\
      source_lfpMember D name<source_lfpWidth D /\
      source_nestArity ctx name=LENGTH(source_lfpParams D)+LENGTH(source_lfpIndices D(source_lfpMember D name)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_POS_OUTSIDE_KEY] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`APPEND(blocks:source_lfp_datum list)[current]`;
    `r:source_calls`;`ctx:source_nest_ctx`;`t:source_pos_tree`]SOURCE_POS_NODE_DATUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `D:source_lfp_datum` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `D:source_lfp_datum` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `MEM(D:source_lfp_datum)(APPEND blocks[current])` THEN REWRITE_TAC[MEM_APPEND;MEM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC SUBST_ALL_TAC) THEN
  UNDISCH_TAC `MEM(source_keyName(source_posKey t))(source_lfpNames current)` THEN ASM_REWRITE_TAC[]);;
let source_positivity_outside_keys_theorems=[
 "SOURCE_POS_DERIV_OUTSIDE_KEYS",SOURCE_POS_DERIV_OUTSIDE_KEYS;
 "SOURCE_POS_SEED_OUTSIDE_KEYS",SOURCE_POS_SEED_OUTSIDE_KEYS;
 "SOURCE_POS_NODE_PRIOR_DATUM",SOURCE_POS_NODE_PRIOR_DATUM];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY OUTSIDE KEYS VERIFIED] %s\n%!" name)source_positivity_outside_keys_theorems;;
