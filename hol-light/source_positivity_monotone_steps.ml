(* Sequential positivity steps use the original annotated domain after
   transferring each normalized field. No simultaneous-fit premise is used. *)
open Con_leche;;
open Source_positivity_monotone_context;;
open Source_nested_telescope_context;;
open Source_positivity_derivation_reading;;
open Source_type_context;;
open Source_hole_frames;;
open Source_hole_spines;;
open Source_normal_telescope;;
let SOURCE_POS_TYPED_OPEN_NORMAL_MONO = prove
 (`!S cval env phi r ctx prog d A B kind nd ts rel.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_posDeriv r env ctx(SourcePosField prog d 0 A kind nd)ts /\
   source_nestedTypedOn S cval env phi rel d(EForall A B) /\
   source_monoOn S cval env phi rel(source_readAt d nd) ==>
   source_nestedTypedOn S cval env phi(source_underRel S cval env phi rel(source_readAt d nd))
    (SUC d)(source_inst1(EFVar d A)0 B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_NESTED_TYPED_ON;SOURCE_UNDER_REL] THEN
  MAP_EVERY X_GEN_TAC[`sigma:num->V`;`sigma':num->V`] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:V`(X_CHOOSE_THEN `rho:num->V`(X_CHOOSE_THEN `rho':num->V` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_framedTypeAt S cval env phi rho d(EForall A B) /\
   source_framedTypeAt S cval env phi rho' d(EForall A B)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NESTED_TYPED_ON];ALL_TAC] THEN
  SUBGOAL_THEN `interp S cval env(source_readAt d A)phi rho=interp S cval env(source_readAt d nd)phi rho /\
   interp S cval env(source_readAt d A)phi rho'=interp S cval env(source_readAt d nd)phi rho'` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN ASM_MESON_TAC[SOURCE_POS_FIELD_READING;SOURCE_FRAMED_TYPE_AT_DOMAIN];ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC SOURCE_FRAMED_TYPE_AT_OPEN THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_MONO_ON;SOURCE_SUBSET_V]);;
let SOURCE_POS_MONOTONE_TELE_STEP = prove
 (`!S cval env phi r ctx prog base j A B kind nd ts nds rel.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_posDeriv r env ctx(SourcePosField prog(base+j)0 A kind nd)ts /\
   source_posMonoContext S ctx prog(base+j)rel /\
   source_nestedTypedOn S cval env phi rel(base+j)(EForall A B) /\
   source_monoOn S cval env phi rel(source_readAt(base+j)A) /\
   (!rel'. source_posMonoContext S ctx prog(base+SUC j)rel' /\
    source_nestedTypedOn S cval env phi rel'(base+SUC j)(source_inst1(EFVar(base+j)A)0 B) ==>
    source_teleMono S cval env phi rel'(source_readFields(base+SUC j)nds)) ==>
   source_teleMono S cval env phi rel(source_readFields(base+j)(CONS nd nds))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nestedTypedOn S cval env phi rel(base+j)A` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NESTED_TYPED_DOMAIN THEN EXISTS_TAC `B:kexpr` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_monoOn S cval env phi rel(source_readAt(base+j)nd)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;`ctx:source_nest_ctx`;
     `prog:source_nest_hole list`;`base+j`;`0`;`A:kexpr`;`kind:source_nest_kind`;`nd:kexpr`;`ts:source_pos_tree list`;
     `rel:(num->V)->(num->V)->bool`]SOURCE_POS_TYPED_NORMAL_MONO) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_READ_FIELDS;SOURCE_TELE_MONO] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `source_underRel S cval env phi rel(source_readAt(base+j)nd)`) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_MONO_CONTEXT_UNDER THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_POS_TYPED_OPEN_NORMAL_MONO THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
     `kind:source_nest_kind`;`ts:source_pos_tree list`] THEN ASM_REWRITE_TAC[]]);;
let SOURCE_POS_MONOTONE_REDUCTION = prove
 (`!S cval env phi rel d e out.
   SetTheory S /\ source_nestedTypedOn S cval env phi rel d e /\
   source_redClaim S cval env phi d e out /\ source_monoOn S cval env phi rel(source_readAt d out) ==>
   source_monoOn S cval env phi rel(source_readAt d e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_MONO_ON_EQUAL THEN
  MAP_EVERY EXISTS_TAC[`\rho:num->V. source_framedTypeAt S cval env phi rho d e`;`source_readAt d out`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_NESTED_TYPED_ON];ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_RED]]);;
let source_positivity_monotone_steps_theorems=[
 "SOURCE_POS_TYPED_OPEN_NORMAL_MONO",SOURCE_POS_TYPED_OPEN_NORMAL_MONO;
 "SOURCE_POS_MONOTONE_TELE_STEP",SOURCE_POS_MONOTONE_TELE_STEP;
 "SOURCE_POS_MONOTONE_REDUCTION",SOURCE_POS_MONOTONE_REDUCTION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY MONOTONE STEPS VERIFIED] %s\n%!" name)source_positivity_monotone_steps_theorems;;
