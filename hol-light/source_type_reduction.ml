(* Type-valued reduction under an actual annotated source context, including
   an opened and reabstracted Pi codomain. No global whnf-reading oracle is
   assumed: these facts consume the existing source reduction judgment. *)
open Con_leche;;
open Source_syntax;;
open Source_frame;;
open Source_context;;
open Source_claims;;
open Source_io;;
open Source_full;;
open Source_iota_fit;;
open Source_type_sort;;
open Source_fast_point;;
open Source_telescope_read;;
let SOURCE_READER_TYPE_RED = prove
 (`!S cval env phi d Gamma rho e out. SetTheory S /\
   source_iotaGood S cval env phi d Gamma rho e /\ GSat S cval env Gamma phi rho /\
   source_gradedTy S cval env phi rho(source_readAt d e) /\ source_redClaim S cval env phi d e out ==>
   source_iotaGood S cval env phi d Gamma rho out /\
   source_gradedTy S cval env phi rho(source_readAt d out) /\
   interp S cval env(source_readAt d e)phi rho=interp S cval env(source_readAt d out)phi rho`,
  REWRITE_TAC[SOURCE_GRADEDTY] THEN MESON_TAC[SOURCE_READER_GOOD_RED;ST_ISTY_NE_PT]);;
let SOURCE_REABSTRACT_PI_LEAVES = prove
 (`!d A body out. source_wscoped(SUC d)out /\ source_leavesSub out(source_inst1(EFVar d A)0 body) ==>
   source_leavesSub(EForall A(source_abstract1 d 0 out))(EForall A body)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`d:num`;`A:kexpr`;`body:kexpr`;`out:kexpr`] SOURCE_INFERRED_PI_LEAVES) THEN
  ASM_REWRITE_TAC[SOURCE_LEAVES_SUB;SOURCE_FVARLEAVES]);;
let SOURCE_RED_FORALL_OPEN = prove
 (`!S cval env phi d A B out. SetTheory S /\
   source_redClaim S cval env phi(SUC d)(source_inst1(EFVar d A)0 B)out ==>
   source_redClaim S cval env phi d(EForall A B)(EForall A(source_abstract1 d 0 out))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_RED_CLAIM] THEN DISCH_TAC THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[SOURCE_FRAME_PI_PARTS](ASSUME `source_frame d(EForall A B)`)) THEN
  SUBGOAL_THEN `source_frame(SUC d)(source_inst1(EFVar d A)0 B)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_OPEN THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame(SUC d)out /\ source_leavesSub out(source_inst1(EFVar d A)0 B)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RED_CLAIM];ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC SOURCE_FRAME_INFERRED_PI THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC SOURCE_REABSTRACT_PI_LEAVES THEN ASM_MESON_TAC[SOURCE_FRAME];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_iotaGood S cval env phi d Gamma rho(EForall A B)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_IOTA_GOOD];ALL_TAC] THEN
  SUBGOAL_THEN `source_gradedTy S cval env phi rho(source_readAt d(EForall A B))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_GRADEDTY] THEN REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN;interp] THEN
    ASM_SIMP_TAC[ST_ISTY_PIV];ALL_TAC] THEN
  SUBGOAL_THEN `!x. st_mem S x(interp S cval env(source_readAt d A)phi rho) ==>
    source_gradedTy S cval env phi(vpush x rho)(source_readAt(SUC d)out) /\
    interp S cval env(source_closeN d 1 B)phi(vpush x rho)=
     interp S cval env(source_readAt(SUC d)out)phi(vpush x rho)` ASSUME_TAC THENL
   [X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;
      `Gamma:kexpr list`;`rho:num->V`;`A:kexpr`;`B:kexpr`;`x:V`] SOURCE_READER_GOOD_OPEN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`SUC d`;
      `CONS(source_readAt d A)Gamma`;`vpush x rho`;`source_inst1(EFVar d A)0 B`;`out:kexpr`]
      SOURCE_READER_TYPE_RED) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt d(EForall A(source_abstract1 d 0 out))=
    EForall(source_readAt d A)(source_readAt(SUC d)out)` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_READ_ABSTRACT_PI THEN ASM_MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED_RANGE];ALL_TAC] THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[GSYM SOURCE_READ_AT](REWRITE_RULE[SOURCE_READ_AT;SOURCE_CLOSEN;GradedDenoted;GSYM ONE]
    (ASSUME `GradedDenoted S cval env(source_readAt d(EForall A B))phi rho`))) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GradedDenoted] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_GRADEDTY];
    REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN;interp;GSYM ONE] THEN REWRITE_TAC[GSYM SOURCE_READ_AT] THEN
    MATCH_MP_TAC ST_PIV_CONGR THEN ASM_MESON_TAC[]]);;
let source_type_reduction_theorems = [
 "SOURCE_READER_TYPE_RED",SOURCE_READER_TYPE_RED;
 "SOURCE_REABSTRACT_PI_LEAVES",SOURCE_REABSTRACT_PI_LEAVES;
 "SOURCE_RED_FORALL_OPEN",SOURCE_RED_FORALL_OPEN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE TYPE REDUCTION VERIFIED] %s\n%!" name)source_type_reduction_theorems;;
