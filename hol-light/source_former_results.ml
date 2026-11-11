(* The actual mutual agreement run fixes the stored result universe of
   each checked former; names and universe parameter lists are preserved. *)
open Con_leche;;
open Level_compare;;
open Source_former_parameters;;
open Source_block_parameter_fit;;
let SOURCE_FORMER_SORT = new_definition
 `source_formerSort cv=match SND(source_piBinders(cv_type cv)) with ESort s -> s | _ -> LZero`;;
let SOURCE_BLOCK_FORMER_SORT = prove
 (`!r env np ms cv s. source_checkBlockTele r env np ms=INR(cv,s) ==> source_formerSort cv=s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`np:num`;`ms:source_member_shape`;`cv:constant_val`;`s:klevel`]
   SOURCE_BLOCK_TELE_SHAPE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ds:kexpr list` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[SOURCE_FORMER_SORT] THEN
  UNDISCH_TAC `source_mkPis ds(ESort s)=cv_type cv` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[SOURCE_PI_BINDERS_MK_SORT;SND]);;
let SOURCE_BLOCK_MEMBER_SORT = prove
 (`!r env p isRec out cvs p1 cv. source_checkBlockInds r env p isRec=INR(out,(cvs,p1)) /\ MEM cv cvs ==>
   ?ms. MEM ms(source_bs_members p) /\
    source_checkBlockTele r env(source_bs_nP p)ms=INR(cv,source_formerSort cv) /\
    !phi. Level_eval phi(source_formerSort cv)=Level_eval phi(source_bs_resSort p1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BLOCK_INDS_RUN] THEN STRIP_TAC THEN
  UNDISCH_TAC `MEM(cv:constant_val)cvs` THEN ASM_REWRITE_TAC[MEM;MEM_MAP] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `z:constant_val#klevel` STRIP_ASSUME_TAC)) THENL
   [EXISTS_TAC `ms:source_member_shape` THEN ASM_REWRITE_TAC[MEM;SOURCE_BLOCK_SORT_FIELDS] THEN
    SUBGOAL_THEN `source_formerSort(FST(q:constant_val#klevel))=SND q` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_BLOCK_FORMER_SORT;PAIR];ASM_REWRITE_TAC[PAIR]];
    SUBGOAL_THEN `?ms'. MEM ms' rest /\ source_checkBlockTele r env(source_bs_nP p)ms'=INR z`
     (X_CHOOSE_THEN `ms':source_member_shape` STRIP_ASSUME_TAC) THENL
     [ASM_MESON_TAC[SOURCE_BLOCK_TELES_MEMBER];ALL_TAC] THEN
    SUBGOAL_THEN `cv=FST(z:constant_val#klevel)` SUBST_ALL_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `source_formerSort(FST(z:constant_val#klevel))=SND z` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_BLOCK_FORMER_SORT;PAIR];ALL_TAC] THEN
    SUBGOAL_THEN `uc_equiv(SND(z:constant_val#klevel))(SND(q:constant_val#klevel))=SOME T` ASSUME_TAC THENL
     [MP_TAC(SPECL[`qs:(constant_val#klevel)list`;`r:source_calls`;`env:kenv`;`source_bs_nP p`;
      `FST(q:constant_val#klevel)`;`SND(q:constant_val#klevel)`] SOURCE_BLOCK_AGREE_SORTS) THEN
      ASM_REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[];ALL_TAC] THEN
    EXISTS_TAC `ms':source_member_shape` THEN ASM_REWRITE_TAC[MEM;SOURCE_BLOCK_SORT_FIELDS;PAIR] THEN
    ASM_MESON_TAC[UC_EQUIV_SOUND]]);;
let SOURCE_SUM_TELE_SIGNATURE = prove
 (`!r env cv n cv0 out s. cv_name cv0=cv_name cv /\ cv_lparams cv0=cv_lparams cv /\
   source_checkSumTele r env cv n cv0=INR(out,s) ==>
   cv_name out=cv_name cv /\ cv_lparams out=cv_lparams cv`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_SUM_TELE] THEN
  STRUCT_CASES_TAC(ISPEC `source_stripPis n(cv_type cv0)`(cases "option")) THENL
   [REWRITE_TAC[SOURCE_BIND_SUCCESS;LET_DEF;LET_END_DEF;injectivity "sum";PAIR_EQ;cv_name;cv_lparams] THEN MESON_TAC[cv_name;cv_lparams];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `a:kexpr list#kexpr`(cases "prod")) THEN
  STRUCT_CASES_TAC(ISPEC `y:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;LET_DEF;LET_END_DEF;injectivity "sum";PAIR_EQ;cv_name;cv_lparams] THEN MESON_TAC[cv_name;cv_lparams]);;
let SOURCE_BLOCK_FORMER_SIGNATURE = prove
 (`!r env np ms cv s. source_checkBlockTele r env np ms=INR(cv,s) ==>
   cv_name cv=cv_name(source_ms_cvT ms) /\ cv_lparams cv=cv_lparams(source_ms_cvT ms)`,
  REWRITE_TAC[SOURCE_BLOCK_TELE_RUN;FST;SND] THEN MESON_TAC[SOURCE_SUM_TELE_SIGNATURE]);;
let SOURCE_BLOCK_TELES_NAMES = prove
 (`!members r env np qs. source_checkBlockTeles r env np members=INR qs ==>
   MAP(\q. cv_name(FST q))qs=MAP(\ms. cv_name(source_ms_cvT ms))members`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_TELES;SOURCE_BIND_SUCCESS;injectivity "sum";MAP] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[MAP] THEN
  ASM_MESON_TAC[SOURCE_BLOCK_FORMER_SIGNATURE;PAIR]);;
let SOURCE_BLOCK_INDS_NAMES = prove
 (`!r env p isRec out cvs p1. source_checkBlockInds r env p isRec=INR(out,(cvs,p1)) ==>
   MAP cv_name cvs=source_memberNames p /\ source_memberNames p1=source_memberNames p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BLOCK_INDS_RUN] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_BLOCK_MEMBER_NAMES;SOURCE_BLOCK_SORT_FIELDS;MAP;GSYM MAP_o;o_DEF] THEN
  ASM_MESON_TAC[SOURCE_BLOCK_FORMER_SIGNATURE;SOURCE_BLOCK_TELES_NAMES;PAIR]);;
let source_former_results_theorems = [
 "SOURCE_BLOCK_FORMER_SORT",SOURCE_BLOCK_FORMER_SORT;
 "SOURCE_BLOCK_MEMBER_SORT",SOURCE_BLOCK_MEMBER_SORT;
 "SOURCE_SUM_TELE_SIGNATURE",SOURCE_SUM_TELE_SIGNATURE;
 "SOURCE_BLOCK_FORMER_SIGNATURE",SOURCE_BLOCK_FORMER_SIGNATURE;
 "SOURCE_BLOCK_TELES_NAMES",SOURCE_BLOCK_TELES_NAMES;
 "SOURCE_BLOCK_INDS_NAMES",SOURCE_BLOCK_INDS_NAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FORMER RESULTS VERIFIED] %s\n%!" name)source_former_results_theorems;;
