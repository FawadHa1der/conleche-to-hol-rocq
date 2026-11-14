(* Strong grading of exact retained constructor records reflects to the
   frozen prior model. This retains typed dependent fibres, which cannot
   be recovered merely from membership of the overall product type. *)
open Con_leche;;
open Source_resolution_fields;;
open Source_resolution_semantic_rows;;
open Source_constructor_reading_parts;;
let SOURCE_GRADED_MK_PIS_FIELDS = prove
 (`!fs S cval env phi rho body. GradedDenoted S cval env(source_mkPis fs body)phi rho ==>
   source_goodFields S cval env phi rho fs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_MK_PIS;SOURCE_GOOD_FIELDS;GradedDenoted;SOURCE_GRADEDTY] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:V` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `body:kexpr` THEN ASM_MESON_TAC[]);;
let SOURCE_GRADED_READ_CTOR_FIELDS = prove
 (`!S cval env phi rho d n e. GradedDenoted S cval env(source_readAt d e)phi rho ==>
   source_goodFields S cval env phi rho(source_readCtorFields d n e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_READ_CTOR_FIELDS;SOURCE_READ_CTOR_PARTS] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x:kexpr list#kexpr` ASSUME_TAC)
    (ISPEC `source_stripPis n(source_readAt d e)`(cases "option")) THEN
  ASM_REWRITE_TAC[FST;SOURCE_GOOD_FIELDS] THEN
  MATCH_MP_TAC SOURCE_GRADED_MK_PIS_FIELDS THEN EXISTS_TAC `SND(x:kexpr list#kexpr)` THEN
  SUBGOAL_THEN `source_readAt d e=source_mkPis(FST(x:kexpr list#kexpr))(SND x)` (fun th->ASM_REWRITE_TAC[GSYM th]) THEN
  MP_TAC(SPECL[`n:num`;`source_readAt d e`;`FST(x:kexpr list#kexpr)`;`SND(x:kexpr list#kexpr)`]SOURCE_STRIP_PIS_REBUILD) THEN
  ASM_REWRITE_TAC[PAIR] THEN MESON_TAC[]);;
let SOURCE_RESOLVED_RECORD_GRADED = prove
 (`!S cval env next out phi rho d e. source_retainedNames cval env next out /\
   env_tables out=env_tables env /\ source_constsResolve env e /\
   source_framedTypeAt S next out phi rho d e ==>
   source_gradedTy S cval env phi rho(source_readAt d e) /\
   !n. source_goodFields S cval env phi rho(source_readCtorFields d n e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_constsResolve env(source_readAt d e)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RESOLVE_READ_AT];ALL_TAC] THEN
  SUBGOAL_THEN `source_gradedTy S next out phi rho(source_readAt d e)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_GRADE];ALL_TAC] THEN
  SUBGOAL_THEN `source_gradedTy S cval env phi rho(source_readAt d e)` ASSUME_TAC THENL
   [UNDISCH_TAC `source_gradedTy S next out phi rho(source_readAt d e)` THEN
    ASM_SIMP_TAC[SOURCE_GRADEDTY;SOURCE_RESOLVED_GRADE;SOURCE_RESOLVED_INTERP];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_GRADEDTY;SOURCE_GRADED_READ_CTOR_FIELDS]);;
let SOURCE_RECURSIVE_ROWS_GRADED = prove
 (`!S cval env next out phi rho d. !cs:(constant_val#num)list. !qs:(source_nest_kind list#kexpr)list.
   source_retainedNames cval env next out /\ env_tables out=env_tables env /\
   ALL2(\c q. source_constsResolve env(SND q))cs qs /\
   ALL2(\c q. source_framedTypeAt S next out phi rho d(SND q))cs qs ==>
   ALL2(\c q. source_gradedTy S cval env phi rho(source_readAt d(SND q)) /\
     source_goodFields S cval env phi rho(source_readCtorFields d(SND c)(SND q)))cs qs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ALL2_MONO THEN
  EXISTS_TAC `\c:constant_val#num. \q:source_nest_kind list#kexpr.
    source_constsResolve env(SND q) /\ source_framedTypeAt S next out phi rho d(SND q)` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_RESOLVED_RECORD_GRADED];
    MATCH_MP_TAC SOURCE_ALL2_CONJOIN THEN ASM_REWRITE_TAC[]]);;
let SOURCE_RECURSIVE_ROOT_GRADED = prove
 (`!S cval env next out phi rho d. !css:((constant_val#num)list)list. !outs:((source_nest_kind list#kexpr)list)list.
   source_retainedNames cval env next out /\ env_tables out=env_tables env /\
   ALL2(ALL2(\c q. source_constsResolve env(SND q)))css outs /\
   ALL2(ALL2(\c q. source_framedTypeAt S next out phi rho d(SND q)))css outs ==>
   ALL2(ALL2(\c q. source_gradedTy S cval env phi rho(source_readAt d(SND q)) /\
     source_goodFields S cval env phi rho(source_readCtorFields d(SND c)(SND q))))css outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ALL2_MONO THEN
  EXISTS_TAC `\cs:(constant_val#num)list. \qs:(source_nest_kind list#kexpr)list.
    ALL2(\c q. source_constsResolve env(SND q))cs qs /\
    ALL2(\c q. source_framedTypeAt S next out phi rho d(SND q))cs qs` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_RECURSIVE_ROWS_GRADED];
    MATCH_MP_TAC SOURCE_ALL2_CONJOIN THEN ASM_REWRITE_TAC[ETA_AX]]);;
let source_recursive_record_grading_theorems = [
 "SOURCE_GRADED_MK_PIS_FIELDS",SOURCE_GRADED_MK_PIS_FIELDS;
 "SOURCE_GRADED_READ_CTOR_FIELDS",SOURCE_GRADED_READ_CTOR_FIELDS;
 "SOURCE_RESOLVED_RECORD_GRADED",SOURCE_RESOLVED_RECORD_GRADED;
 "SOURCE_RECURSIVE_ROWS_GRADED",SOURCE_RECURSIVE_ROWS_GRADED;
 "SOURCE_RECURSIVE_ROOT_GRADED",SOURCE_RECURSIVE_ROOT_GRADED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE RECORD GRADING VERIFIED] %s\n%!" name)source_recursive_record_grading_theorems;;
