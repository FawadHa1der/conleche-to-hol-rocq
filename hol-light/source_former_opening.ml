(* Opening a checked stored former always succeeds at its declared
   parameter count. This is derived from its telescope, not an extra guard. *)
open Con_leche;;
open Source_former_parameters;;
let SOURCE_INST1_PI_COUNT = prove
 (`!e v k. LENGTH(FST(source_piBinders e))<=LENGTH(FST(source_piBinders(source_inst1 v k e)))`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_INST1;SOURCE_PI_BINDERS;FST;LENGTH;LE_0;LE_SUC] THEN ASM_MESON_TAC[]);;
let SOURCE_OPEN_PIS_EXISTS = prove
 (`!n e i. n<=LENGTH(FST(source_piBinders e)) ==> ?q. source_openPisAtFvars n e i=SOME q`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_OPEN_PIS_FVARS] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_PI_BINDERS;FST;LENGTH;LE_SUC;LE;NOT_SUC;SOURCE_OPEN_PIS_FVARS;SOURCE_OPTION_MAP_SOME] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `n<=LENGTH(FST(source_piBinders(source_inst1(EFVar i a0)0 a1)))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INST1_PI_COUNT;LE_TRANS];ASM_MESON_TAC[]]);;
let SOURCE_STORED_FORMER_OPEN = prove
 (`!r env np ms cv s. source_checkBlockTele r env np ms=INR(cv,s) ==>
   ?vars tail. source_openPisAtFvars np(cv_type cv)0=SOME(vars,tail)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`np:num`;`ms:source_member_shape`;`cv:constant_val`;`s:klevel`]
   SOURCE_BLOCK_TELE_SHAPE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ds:kexpr list` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `np<=LENGTH(FST(source_piBinders(cv_type cv)))` ASSUME_TAC THENL
   [UNDISCH_TAC `source_mkPis ds(ESort s)=cv_type cv` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[SOURCE_PI_BINDERS_MK_SORT;FST;LE_ADD];
    ASM_MESON_TAC[SOURCE_OPEN_PIS_EXISTS;PAIR]]);;
let source_former_opening_theorems = [
 "SOURCE_INST1_PI_COUNT",SOURCE_INST1_PI_COUNT;
 "SOURCE_OPEN_PIS_EXISTS",SOURCE_OPEN_PIS_EXISTS;
 "SOURCE_STORED_FORMER_OPEN",SOURCE_STORED_FORMER_OPEN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FORMER OPENING VERIFIED] %s\n%!" name)source_former_opening_theorems;;
