(* A projection's actual singleton constructor metadata selects row zero
   of its installed carrier witness. The raw constructor and field count
   are recovered from the installed native domain record. *)
open Con_leche;;
open Source_block_telescope;;
open Source_stored_lfp_data;;
open Source_stored_lfp_state;;
open Source_stored_lfp_signature;;
open Source_stored_lfp_ctor_domains;;
open Source_stored_ctor_field_length;;
open Source_ctor_access;;
open Source_hole_spines;;
let singleton_row_debug name : tactic = fun goal -> print_endline name; print_goal goal; ALL_TAC goal;;
let SOURCE_LFP_PROJECTION_SINGLETON_ROW = prove
 (`!S D env cval m n fcv caps cn cv np nf phi params X idx j xs.
   source_lfpFormerRecord S D env cval /\
   source_nthOption(source_lfpNames D)m=SOME n /\ Env_find env n=SOME(CIIndAll fcv caps) /\
   caps_ctors caps=[cn] /\ Env_find env cn=SOME(CICtor cv np nf) /\
   source_lfpConstructorDomains S D env /\ source_lfpCtorRawSyntax cv /\
   source_lfpParamSat S D phi params /\
   c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi params)X /\
   source_lfpFit S D phi params X m idx j xs ==>
   j=0 /\ cv_name cv=cn /\ np=LENGTH(source_lfpParams D) /\
   ?fs. source_nthOption(source_lfpFields D m)0=SOME fs /\
    source_lfpCtorDomain S D m 0 cv nf /\ LENGTH fs=nf /\ LENGTH(xs:V list)=nf /\
    source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi
      (source_lfpFrame S D phi params X)fs xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpFormerEntry D env m n fcv caps` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_FORMER_SYNTAX_LOOKUP THEN
    ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpCtorNames D m=[cn] /\ m<source_lfpMembers D` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY;SOURCE_NTH_OPTION_RUN;SOURCE_LFP_MEMBERS];ALL_TAC] THEN
  UNDISCH_TAC `source_lfpFit S D phi params X m idx j xs` THEN
  REWRITE_TAC[SOURCE_LFP_FIT;SOURCE_CTOR_FITS_AT] THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:kexpr list` STRIP_ASSUME_TAC) THEN
  MP_TAC(REWRITE_RULE[SOURCE_LFP_CONSTRUCTOR_DOMAINS]
    (ASSUME `source_lfpConstructorDomains S D env`)) THEN
  DISCH_THEN(MP_TAC o SPECL[`m:num`;`j:num`;`fs:kexpr list`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `actual:constant_val`(X_CHOOSE_THEN `fields:num` STRIP_ASSUME_TAC)) THEN
  singleton_row_debug "SINGLETON_BEFORE_ZERO" THEN
  SUBGOAL_THEN `j=0` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name actual)` THEN
    ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN;LENGTH;LT_SUC_LE;LE] THEN MESON_TAC[];ALL_TAC] THEN
  singleton_row_debug "SINGLETON_AFTER_ZERO" THEN
  SUBGOAL_THEN `source_nthOption(source_lfpCtorNames D m)0=SOME cn` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_NTH_OPTION;LENGTH;LT_0;EL;HD];ALL_TAC] THEN
  singleton_row_debug "SINGLETON_BEFORE_LOOKUP" THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`m:num`;`0`;`fs:kexpr list`;
    `cn:kname`;`cv:constant_val`;`np:num`;`nf:num`]SOURCE_LFP_CONSTRUCTOR_DOMAINS_LOOKUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  singleton_row_debug "SINGLETON_BEFORE_LENGTH" THEN
  SUBGOAL_THEN `LENGTH(fs:kexpr list)=nf` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_CTOR_FIELDS_LENGTH THEN
    MAP_EVERY EXISTS_TAC[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`0`;`cv:constant_val`;
      `phi:kname->num`;`params:num->V`;`X:num->V`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `fs:kexpr list` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH]);;
let source_projection_singleton_row_theorems=[
 "SOURCE_LFP_PROJECTION_SINGLETON_ROW",SOURCE_LFP_PROJECTION_SINGLETON_ROW];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION SINGLETON ROW VERIFIED] %s\n%!" name)source_projection_singleton_row_theorems;;
