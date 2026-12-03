(* The actual K metadata test and accepted declaration invariant force
   the selected stored constructor to be the unique nullary row. *)
open Con_leche;;

open Source_rec_store;;
open Source_k_capability_state;;
open Source_stored_lfp_signature;;
open Source_stored_ctor_return_arities;;
open Source_stored_ctor_raw_head;;
open Source_stored_single_nullary_shape;;
let SOURCE_STORED_K_NULLARY_FIELDS = prove
 (`!S D env m n former caps j cv nf np phi params fs.
   SetTheory S /\ source_kShapeState env /\ source_lfpTableShape D /\ m<source_lfpMembers D /\
   source_lfpFormerEntry D env m n former caps /\ source_nthOption(source_lfpNames D)m=SOME n /\
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\ source_lfpCtorReturnArity D m cv nf /\
   Env_find env(cv_name cv)=SOME(CICtor cv np nf) /\ source_recRuleKOf(Env_find env)(cv_name cv) /\
   source_lfpParamSat S D phi params /\ source_nthOption(source_lfpFields D m)j=SOME fs ==>
   source_lfpFields D m=[[]] /\ j=0 /\ nf=0 /\ fs:kexpr list=[]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpCtorReturnGuard D m cv nf` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_CTOR_RETURN_ARITY_GUARD THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `getAppFn(source_piResult(cv_type cv))=EConst n(MAP LParam(cv_lparams cv))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_STORED_CTOR_RAW_RETURN_HEAD THEN MAP_EVERY EXISTS_TAC[`D:source_lfp_datum`;`m:num`;`nf:num`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `Env_find env n=SOME(CIIndAll former caps)` ASSUME_TAC THENL
   [ACCEPT_TAC(CONJUNCT1(REWRITE_RULE[SOURCE_LFP_FORMER_ENTRY](ASSUME `source_lfpFormerEntry D env m n former caps`)));ALL_TAC] THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[SOURCE_REC_RULE_K_OF;
    ASSUME `Env_find env(cv_name cv)=SOME(CICtor cv np nf)`;
    ASSUME `getAppFn(source_piResult(cv_type cv))=EConst n(MAP LParam(cv_lparams cv))`;
    ASSUME `Env_find env n=SOME(CIIndAll former caps)`]
    (ASSUME `source_recRuleKOf(Env_find env)(cv_name cv)`)) THEN
  SUBGOAL_THEN `LENGTH(caps_ctors caps)=1` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_K_SHAPE_LOOKUP THEN MAP_EVERY EXISTS_TAC[`env:kenv`;`n:kname`;`former:constant_val`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`m:num`;`n:kname`;`former:constant_val`;
    `caps:ind_caps`;`j:num`;`cv:constant_val`;`phi:kname->num`;`params:num->V`;`fs:kexpr list`]
    SOURCE_STORED_SINGLE_NULLARY_FIELDS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ACCEPT_TAC(REWRITE_RULE[ASSUME `nf=0`](ASSUME `source_lfpCtorDomain S D m j cv nf`));ASM_REWRITE_TAC[]]);;
let source_stored_k_nullary_fields_theorems=["SOURCE_STORED_K_NULLARY_FIELDS",SOURCE_STORED_K_NULLARY_FIELDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED K NULLARY FIELDS VERIFIED] %s\n%!" name)source_stored_k_nullary_fields_theorems;;
