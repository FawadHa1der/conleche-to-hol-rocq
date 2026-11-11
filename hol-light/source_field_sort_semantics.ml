(* Actual field-sort acceptance gives universe membership in a satisfying
   field context. Context construction is kept explicit for the subsequent
   parameter/hole telescope installation proof. *)
open Con_leche;;
open Set_theory_universe;;
open Set_theory_types;;
open Level_compare;;
open Source_syntax;;
open Source_context;;
open Source_claims;;
open Source_full;;
open Source_iota_fit;;
open Source_semantic_services;;
open Source_declaration_semantics;;
open Source_block_constructors;;
open Source_field_sort_runs;;
let SOURCE_CHECKED_FIELD_UNIVERSE = prove
 (`!S cval env phi r d A ty u Gamma rho. SetTheory S /\ source_callsSound S cval env phi r /\
   source_call_infer r env d A=INR ty /\ source_ensureSort r env d ty=INR u /\
   source_iotaGood S cval env phi d Gamma rho A /\ GSat S cval env Gamma phi rho ==>
   GradedDenoted S cval env(source_readAt d A)phi rho /\
   st_mem S(interp S cval env(source_readAt d A)phi rho)(st_typeU S(Level_eval phi u))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_IOTA_GOOD] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_FULL_TYPE_IN_SORT THEN MAP_EVERY EXISTS_TAC[`ty:kexpr`;`Gamma:kexpr list`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SOUND];ASM_MESON_TAC[SOURCE_DECLARATION_SORT_CLAIM]]);;
let SOURCE_TYPEU_WITHIN_TG = prove
 (`!S u v A. SetTheory S /\ u<=v /\ st_mem S A(st_typeU S u) ==> st_mem S A(st_tg S v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SET_THEORY;st_mem;st_typeU;st_univ;st_tg] THEN
  MESON_TAC[C_MEM_TYU;C_TG_MONO]);;
let SOURCE_FIELD_COMPONENT_BOUND = prove
 (`!S cval env phi r n large s np fvs idxArgs us j fv Gamma rho.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_checkStructFieldSortsI r env F large s np fvs idxArgs n=INR us /\ j<n /\
   source_nthOption fvs j=SOME fv /\ source_iotaGood S cval env phi(np+j)Gamma rho(source_fvarTypeD fv) /\
   GSat S cval env Gamma phi rho ==>
   GradedDenoted S cval env(source_readAt(np+j)(source_fvarTypeD fv))phi rho /\
   st_mem S(interp S cval env(source_readAt(np+j)(source_fvarTypeD fv))phi rho)(st_tg S(Level_eval phi s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`n:num`;`r:source_calls`;`env:kenv`;`large:bool`;`s:klevel`;`np:num`;
    `fvs:kexpr list`;`idxArgs:kexpr list`;`us:klevel list`;`j:num`] SOURCE_FIELD_SORTS_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `fv':kexpr`(X_CHOOSE_THEN `ty:kexpr`
    (X_CHOOSE_THEN `u:klevel` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `fv':kexpr=fv` SUBST_ALL_TAC THENL [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `np+j`;`source_fvarTypeD fv`;`ty:kexpr`;`u:klevel`;`Gamma:kexpr list`;`rho:num->V`]
    SOURCE_CHECKED_FIELD_UNIVERSE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_TYPEU_WITHIN_TG THEN EXISTS_TAC `Level_eval phi u` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[UC_LEQ_SOUND]);;
let source_field_sort_semantics_theorems = [
 "SOURCE_CHECKED_FIELD_UNIVERSE",SOURCE_CHECKED_FIELD_UNIVERSE;
 "SOURCE_TYPEU_WITHIN_TG",SOURCE_TYPEU_WITHIN_TG;
 "SOURCE_FIELD_COMPONENT_BOUND",SOURCE_FIELD_COMPONENT_BOUND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FIELD SORT SEMANTICS VERIFIED] %s\n%!" name)source_field_sort_semantics_theorems;;
