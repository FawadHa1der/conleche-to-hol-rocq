(* The executed generated-signature check forces the prefix's free-variable
   bounds. Pre-existing bvar closure and annotation bounds remain explicit:
   abstraction alone cannot establish either of these two conditions. *)
open Con_leche;;
open Source_rec_typecheck;;
open Source_field_frames;;
let SOURCE_WSCOPED_RANGE_TIGHTEN = prove
 (`!e hi d. source_wscoped hi e /\ source_fvarRange e<=d ==> source_wscoped d e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_WSCOPED;SOURCE_FVARRANGE;LE_0;UC_MAX_LE;LE_SUC_LT] THEN MESON_TAC[]);;
let SOURCE_ABSTRACT_RANGE_INVERSE = prove
 (`!e d k. source_fvarRange(source_abstract1 d k e)<=d ==> source_fvarRange e<=SUC d`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_ABSTRACT1;SOURCE_FVARRANGE;UC_MAX_LE;LE_0] THEN
  REPEAT(GEN_TAC ORELSE COND_CASES_TAC ORELSE STRIP_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_FVARRANGE]) THEN ASM_REWRITE_TAC[LE_SUC] THEN
  ASM_MESON_TAC[LE_SUC_LT;LT_IMP_LE;LE_REFL]);;
let SOURCE_CLOSED_TELESCOPE_PREFIX_FRAMES = prove
 (`!fs gs d body. ALL(\e. source_bvarBound e=0 /\ source_leavesBounded e /\ (?hi. source_wscoped hi e))fs /\
   source_fvarRange(source_closeTelescope(APPEND fs gs)d body)<=d ==>
   source_rawFieldFrames d fs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;APPEND;SOURCE_RAW_FIELD_FRAMES;SOURCE_CLOSE_TELESCOPE;SOURCE_FVARRANGE;UC_MAX_LE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_FRAME] THEN ASM_MESON_TAC[SOURCE_WSCOPED_RANGE_TIGHTEN];
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `gs:kexpr list` THEN EXISTS_TAC `body:kexpr` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_ABSTRACT_RANGE_INVERSE THEN EXISTS_TAC `0` THEN ASM_REWRITE_TAC[]]);;
let SOURCE_CHECKED_GENERATED_PREFIX_FRAMES = prove
 (`!r env g k rc incoming c cv pre. source_genPrefix g=pre /\
   ALL(\e. source_bvarBound e=0 /\ source_leavesBounded e /\ (?hi. source_wscoped hi e))pre /\
   source_classRecTyOk r env g k rc incoming c=INR cv ==>
   source_rawFieldFrames 0 pre`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`g:source_class_gen`;`k:num`;`rc:source_rec_shape`;`incoming:constant_val`;
    `c:num`;`cv:constant_val`]SOURCE_CLASS_REC_TY_GENERATED) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`cv_type cv`]SOURCE_GEN_REC_TY_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `major:kexpr` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC SOURCE_CLOSED_TELESCOPE_PREFIX_FRAMES THEN
  MAP_EVERY EXISTS_TAC[`APPEND(MAP source_fvarTypeD fvs)[major]`;
    `mkAppN(source_motVar g c)(APPEND fvs[EFVar(LENGTH(pre:kexpr list)+LENGTH fvs)major])`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(REWRITE_RULE[SOURCE_CLASS_CONST_RUN](ASSUME `source_classConstOk r env cv=INR T`)) THEN
  ASM_REWRITE_TAC[SOURCE_HAS_FVAR;LE_0;LE] THEN MESON_TAC[]);;
let source_checked_prefix_frames_theorems=[
 "SOURCE_WSCOPED_RANGE_TIGHTEN",SOURCE_WSCOPED_RANGE_TIGHTEN;
 "SOURCE_ABSTRACT_RANGE_INVERSE",SOURCE_ABSTRACT_RANGE_INVERSE;
 "SOURCE_CLOSED_TELESCOPE_PREFIX_FRAMES",SOURCE_CLOSED_TELESCOPE_PREFIX_FRAMES;
 "SOURCE_CHECKED_GENERATED_PREFIX_FRAMES",SOURCE_CHECKED_GENERATED_PREFIX_FRAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CHECKED PREFIX FRAMES VERIFIED] %s\n%!" name)source_checked_prefix_frames_theorems;;
