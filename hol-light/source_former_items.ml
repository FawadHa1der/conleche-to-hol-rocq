(* Keep checked telescope results aligned with their original member position.
   Membership alone cannot justify the capability attached at that position. *)
open Con_leche;;
open Source_block_formers;;
open Source_canonical_context;;
open Source_former_parameters;;
let SOURCE_BLOCK_TELES_INDEX = prove
 (`!members r env np qs j q. source_checkBlockTeles r env np members=INR qs /\
   source_nthOption qs j=SOME q ==>
   ?ms. source_nthOption members j=SOME ms /\ source_checkBlockTele r env np ms=INR q`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_BLOCK_TELES;injectivity "sum"] THEN REPEAT STRIP_TAC THEN
    ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;LENGTH;LT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_TELES;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  STRIP_TAC THEN UNDISCH_TAC `CONS(x:constant_val#klevel)x'=qs` THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)(SPEC `j:num` num_CASES) THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_NTH_OPTION_CONS;injectivity "option"]) THEN
    EXISTS_TAC `h:source_member_shape` THEN ASM_REWRITE_TAC[SOURCE_NTH_OPTION_CONS];
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_NTH_OPTION_CONS]) THEN
    REWRITE_TAC[SOURCE_NTH_OPTION_CONS] THEN FIRST_X_ASSUM(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`np:num`;`x':(constant_val#klevel)list`;`n:num`;`q:constant_val#klevel`]) THEN ASM_REWRITE_TAC[]]);;
let SOURCE_BLOCK_INDS_INDEX = prove
 (`!r env p isRec out cvs p1 j cv. source_checkBlockInds r env p isRec=INR(out,(cvs,p1)) /\
   source_nthOption cvs j=SOME cv ==> ?ms s.
   source_nthOption(source_bs_members p)j=SOME ms /\
   source_checkBlockTele r env(source_bs_nP p)ms=INR(cv,s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BLOCK_INDS_RUN] THEN STRIP_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)(SPEC `j:num` num_CASES) THENL
   [UNDISCH_TAC `source_nthOption(cvs:constant_val list)0=SOME cv` THEN
    ASM_REWRITE_TAC[SOURCE_NTH_OPTION_CONS;injectivity "option"] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    MAP_EVERY EXISTS_TAC[`ms:source_member_shape`;`SND(q:constant_val#klevel)`] THEN
    ASM_REWRITE_TAC[SOURCE_NTH_OPTION_CONS;PAIR];
    UNDISCH_TAC `source_nthOption(cvs:constant_val list)(SUC n)=SOME cv` THEN
    ASM_REWRITE_TAC[SOURCE_NTH_OPTION_CONS;SOURCE_NTH_OPTION_MAP;SOURCE_OPTION_MAP_SOME] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:constant_val#klevel` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `?ms'. source_nthOption rest n=SOME ms' /\ source_checkBlockTele r env(source_bs_nP p)ms'=INR z`
      (X_CHOOSE_THEN `ms':source_member_shape` STRIP_ASSUME_TAC) THENL
     [ASM_MESON_TAC[SOURCE_BLOCK_TELES_INDEX];ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC[`ms':source_member_shape`;`SND(z:constant_val#klevel)`] THEN
    ASM_REWRITE_TAC[SOURCE_NTH_OPTION_CONS] THEN ASM_MESON_TAC[PAIR]]);;
let SOURCE_BLOCK_INDS_INDEX_LENGTH = prove
 (`!r env p isRec out cvs p1 j cv. source_checkBlockInds r env p isRec=INR(out,(cvs,p1)) /\
   source_nthOption cvs j=SOME cv ==>
   LENGTH(source_formerIndices(source_bs_nP p1)cv)=source_ms_nIdx(source_blockMemberAt p1 j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
    `cvs:constant_val list`;`p1:source_block_shape`;`j:num`;`cv:constant_val`] SOURCE_BLOCK_INDS_INDEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `ms:source_member_shape`(X_CHOOSE_THEN `s:klevel` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_bs_members p1=source_bs_members p /\ source_bs_nP p1=source_bs_nP p` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN;SOURCE_BLOCK_SORT_FIELDS];ALL_TAC] THEN
  UNDISCH_TAC `source_nthOption(source_bs_members p)j=SOME ms` THEN REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_BLOCK_MEMBER_AT] THEN
  ASM_MESON_TAC[SOURCE_STORED_FORMER_TELESCOPE]);;
let source_former_items_theorems = [
 "SOURCE_BLOCK_TELES_INDEX",SOURCE_BLOCK_TELES_INDEX;
 "SOURCE_BLOCK_INDS_INDEX",SOURCE_BLOCK_INDS_INDEX;
 "SOURCE_BLOCK_INDS_INDEX_LENGTH",SOURCE_BLOCK_INDS_INDEX_LENGTH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FORMER ITEMS VERIFIED] %s\n%!" name)source_former_items_theorems;;
