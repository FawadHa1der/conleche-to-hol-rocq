(* Directed positivity contexts retain exact accepted hole arities and
   typed raw binders. Inclusion supplies the target binder membership. *)
open Con_leche;;
open Source_occurrence_monotone;;
open Source_nested_telescope_context;;
open Source_nested_typed_reduction;;
open Source_positivity_derivation_reading;;
let SOURCE_POS_MONO_CONTEXT = new_definition
 `source_posMonoContext S ctx prog d rel <=>
   source_hiAt ctx(LENGTH prog)<=d /\
   source_agreesOff rel(source_closedHoles d(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))) /\
   source_occMono S(source_closedOccurrence ctx prog d)rel`;;
let SOURCE_POS_MONO_CONTEXT_UNDER = prove
 (`!S cval env phi ctx prog d rel A. source_posMonoContext S ctx prog d rel ==>
   source_posMonoContext S ctx prog(SUC d)(source_underRel S cval env phi rel A)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_POS_MONO_CONTEXT] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[LE];
    ASM_SIMP_TAC[SOURCE_CLOSED_HOLES_SHIFT] THEN MATCH_MP_TAC SOURCE_AGREES_OFF_UNDER THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_CLOSED_OCC_MONO_UNDER THEN ASM_REWRITE_TAC[]]);;
let SOURCE_POS_TYPED_OPEN_MONO = prove
 (`!S cval env phi rel d A B.
   source_nestedTypedOn S cval env phi rel d(EForall A B) /\
   source_monoOn S cval env phi rel(source_readAt d A) ==>
   source_nestedTypedOn S cval env phi(source_underRel S cval env phi rel(source_readAt d A))
    (SUC d)(source_inst1(EFVar d A)0 B)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NESTED_TYPED_ON;SOURCE_UNDER_REL;SOURCE_MONO_ON;SOURCE_SUBSET_V] THEN
  STRIP_TAC THEN MAP_EVERY X_GEN_TAC[`sigma:num->V`;`sigma':num->V`] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:V`(X_CHOOSE_THEN `rho:num->V`(X_CHOOSE_THEN `rho':num->V` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC SOURCE_FRAMED_TYPE_AT_OPEN THEN ASM_MESON_TAC[]);;
let SOURCE_POS_TYPED_NORMAL_MONO = prove
 (`!S cval env phi r ctx prog d kb e kind nf ts rel.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_posDeriv r env ctx(SourcePosField prog d kb e kind nf)ts /\
   source_nestedTypedOn S cval env phi rel d e /\ source_monoOn S cval env phi rel(source_readAt d e) ==>
   source_nestedTypedOn S cval env phi rel d nf /\ source_monoOn S cval env phi rel(source_readAt d nf)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!rho rho'. rel rho rho' ==>
   source_framedTypeAt S cval env phi rho d nf /\ source_framedTypeAt S cval env phi rho' d nf /\
   interp S cval env(source_readAt d e)phi rho=interp S cval env(source_readAt d nf)phi rho /\
   interp S cval env(source_readAt d e)phi rho'=interp S cval env(source_readAt d nf)phi rho'` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_MESON_TAC[SOURCE_POS_FIELD_READING;SOURCE_NESTED_TYPED_ON];
    ASM_MESON_TAC[SOURCE_NESTED_TYPED_ON;SOURCE_MONO_ON]]);;
let SOURCE_POS_TYPED_PRODUCT_MONO = prove
 (`!S cval env phi rel d A B.
   SetTheory S /\ source_frame d(EForall A B) /\
   source_nestedTypedOn S cval env phi rel d(EForall A B) /\
   source_constOn S cval env phi rel(source_readAt d A) /\
   source_monoOn S cval env phi(source_underRel S cval env phi rel(source_readAt d A))
    (source_readAt(SUC d)(source_inst1(EFVar d A)0 B)) ==>
   source_monoOn S cval env phi rel(source_readAt d(EForall A B))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_FRAMED_PI_READING] THEN
  MATCH_MP_TAC SOURCE_MONO_ON_PI THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SOURCE_FIBRES_TYPED_ON] THEN MAP_EVERY X_GEN_TAC[`rho:num->V`;`rho':num->V`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_framedTypeAt S cval env phi rho d(EForall A B) /\
   source_framedTypeAt S cval env phi rho' d(EForall A B)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NESTED_TYPED_ON];ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
  ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_OPEN;SOURCE_FRAMED_TYPE_AT_GRADE;SOURCE_GRADEDTY]);;
let source_positivity_monotone_context_theorems=[
 "SOURCE_POS_MONO_CONTEXT_UNDER",SOURCE_POS_MONO_CONTEXT_UNDER;
 "SOURCE_POS_TYPED_OPEN_MONO",SOURCE_POS_TYPED_OPEN_MONO;
 "SOURCE_POS_TYPED_NORMAL_MONO",SOURCE_POS_TYPED_NORMAL_MONO;
 "SOURCE_POS_TYPED_PRODUCT_MONO",SOURCE_POS_TYPED_PRODUCT_MONO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY MONOTONE CONTEXT VERIFIED] %s\n%!" name)source_positivity_monotone_context_theorems;;
