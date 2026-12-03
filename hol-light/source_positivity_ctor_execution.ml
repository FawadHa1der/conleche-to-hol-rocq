(* Constructor selection in the actual positivity derivation retains its
   checked crest and exact telescope, with child occurrences in the parent. *)
open Con_leche;;
open Source_positivity_derivation;;
open Source_positivity_node_frames;;
open Source_positivity_field_leaf;;
let SOURCE_POS_CTOR_EXECUTION = new_definition
 `source_posCtorExecution r env ctx prog hi us ds names holes cv nf roots <=>
   ?crest ty u ks nds body children.
    source_nameNodup(cv_lparams cv) /\
    source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
    source_call_infer r env hi crest=INR ty /\ source_ensureSort r env hi ty=INR u /\
    source_posDeriv r env ctx(SourcePosTele prog hi nf 0 crest ks nds body)children /\
    source_nestResHead body /\
    ALL(\x. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)hi x)(getAppArgs body) /\
    (!t. MEM t children ==> MEM t roots)`;;
let SOURCE_POS_CTOR_EXECUTION_MONO = prove
 (`!r env ctx prog hi us ds names holes cv nf roots roots'.
   source_posCtorExecution r env ctx prog hi us ds names holes cv nf roots /\
   (!t. MEM t roots ==> MEM t roots') ==>
   source_posCtorExecution r env ctx prog hi us ds names holes cv nf roots'`,
  REWRITE_TAC[SOURCE_POS_CTOR_EXECUTION] THEN MESON_TAC[]);;
let SOURCE_POS_CTOR_EXECUTIONS_J = new_recursive_definition source_pos_judgement_RECURSION
 `(!r env ctx prog dep kb e kind nf ts. source_posCtorExecutionsJ r env ctx(SourcePosField prog dep kb e kind nf)ts <=> T) /\
  (!r env ctx prog base n j cur ks nds body ts. source_posCtorExecutionsJ r env ctx(SourcePosTele prog base n j cur ks nds body)ts <=> T) /\
  (!r env ctx prog hi us ds names holes cs ts. source_posCtorExecutionsJ r env ctx(SourcePosCtors prog hi us ds names holes cs)ts <=>
   !cv nf. MEM(cv,nf)cs ==> source_posCtorExecution r env ctx prog hi us ds names holes cv nf ts) /\
  (!r env ctx prog us ds grp ts. source_posCtorExecutionsJ r env ctx(SourcePosFrame prog us ds grp)ts <=> T)`;;
let SOURCE_POS_DERIV_CTOR_EXECUTIONS = prove
 (`!r env ctx j ts. source_posDeriv r env ctx j ts ==> source_posCtorExecutionsJ r env ctx j ts`,
  MATCH_MP_TAC SOURCE_POS_DERIV_STRONG_INDUCT THEN REWRITE_TAC[SOURCE_POS_CTOR_EXECUTIONS_J;MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC[`cv0:constant_val`;`nf0:num`] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC) THENL
   [SUBGOAL_THEN `cv0:constant_val=cv /\ nf0:num=nf` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[PAIR_EQ];ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_POS_CTOR_EXECUTION] THEN
    MAP_EVERY EXISTS_TAC[`crest:kexpr`;`ty:kexpr`;`sv:klevel`;`ks:source_nest_kind list`;`nds:kexpr list`;
     `body:kexpr`;`ts:source_pos_tree list`] THEN ASM_REWRITE_TAC[MEM_APPEND] THEN MESON_TAC[];
    MATCH_MP_TAC SOURCE_POS_CTOR_EXECUTION_MONO THEN EXISTS_TAC `ts':source_pos_tree list` THEN
    CONJ_TAC THENL [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[MEM_APPEND] THEN MESON_TAC[]]]);;
let SOURCE_POS_SELECTED_CTOR_EXECUTION = prove
 (`!r env ctx prog hi us ds names holes cs roots cv nf.
   source_posDeriv r env ctx(SourcePosCtors prog hi us ds names holes cs)roots /\ MEM(cv,nf)cs ==>
   source_posCtorExecution r env ctx prog hi us ds names holes cv nf roots`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
   `SourcePosCtors prog hi us ds names holes cs`;`roots:source_pos_tree list`]SOURCE_POS_DERIV_CTOR_EXECUTIONS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[SOURCE_POS_CTOR_EXECUTIONS_J] THEN
   DISCH_THEN(MP_TAC o SPECL[`cv:constant_val`;`nf:num`]) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]]);;
let SOURCE_POS_FIELD_LEAF_PARENT = prove
 (`!ctx prog leaf children roots. source_posFieldLeaf ctx prog leaf children /\
   (!t. MEM t children ==> MEM t roots) ==> source_posFieldLeaf ctx prog leaf roots`,
  REWRITE_TAC[SOURCE_POS_FIELD_LEAF] THEN MESON_TAC[]);;
let source_positivity_ctor_execution_theorems=[
 "SOURCE_POS_CTOR_EXECUTION_MONO",SOURCE_POS_CTOR_EXECUTION_MONO;
 "SOURCE_POS_DERIV_CTOR_EXECUTIONS",SOURCE_POS_DERIV_CTOR_EXECUTIONS;
 "SOURCE_POS_SELECTED_CTOR_EXECUTION",SOURCE_POS_SELECTED_CTOR_EXECUTION;
 "SOURCE_POS_FIELD_LEAF_PARENT",SOURCE_POS_FIELD_LEAF_PARENT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY CTOR EXECUTION VERIFIED] %s\n%!" name)source_positivity_ctor_execution_theorems;;
