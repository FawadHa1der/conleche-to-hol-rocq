(* Canonical raw parameter and index telescopes of an accepted former. *)
open Con_leche;;
open Source_list_inst;;
open Source_block_shape;;
open Source_block_constructors;;
open Source_block_formers;;
let SOURCE_FORMER_PARAMETERS = new_definition
 `source_formerParameters np cv=source_take np(FST(source_piBinders(cv_type cv)))`;;
let SOURCE_FORMER_INDICES = new_definition
 `source_formerIndices np cv=source_drop np(FST(source_piBinders(cv_type cv)))`;;
let SOURCE_TAKE_DROP = prove
 (`!xs:A list. !n. APPEND(source_take n xs)(source_drop n xs)=xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_TAKE;SOURCE_DROP;APPEND] THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_TAKE;SOURCE_DROP;APPEND;NOT_SUC;SUC_SUB1]);;
let SOURCE_TAKE_LENGTH_EQ = prove
 (`!xs:A list. !n. n<=LENGTH xs ==> LENGTH(source_take n xs)=n`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LENGTH;LE;SOURCE_TAKE] THEN MESON_TAC[];ALL_TAC] THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[SOURCE_TAKE;LENGTH;LE_SUC;NOT_SUC;SUC_SUB1]);;
let SOURCE_MK_PIS_APPEND = prove
 (`!xs ys body. source_mkPis(APPEND xs ys)body=source_mkPis xs(source_mkPis ys body)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;SOURCE_MK_PIS]);;
let SOURCE_PI_BINDERS_MK_SORT = prove
 (`!ds s. source_piBinders(source_mkPis ds(ESort s))=(ds,ESort s)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_MK_PIS;SOURCE_PI_BINDERS;FST;SND]);;
let SOURCE_STRIP_MK_PIS = prove
 (`!ds body. source_stripPis(LENGTH ds)(source_mkPis ds body)=SOME(ds,body)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LENGTH;SOURCE_MK_PIS;SOURCE_STRIP_PIS;SOURCE_OPTION_MAP;FST;SND]);;
let SOURCE_STORED_FORMER_TELESCOPE = prove
 (`!r env np ms cv s. source_checkBlockTele r env np ms=INR(cv,s) ==>
   LENGTH(source_formerParameters np cv)=np /\ LENGTH(source_formerIndices np cv)=source_ms_nIdx ms /\
   source_mkPis(source_formerParameters np cv)(source_mkPis(source_formerIndices np cv)(ESort s))=cv_type cv`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`np:num`;`ms:source_member_shape`;`cv:constant_val`;`s:klevel`]
    SOURCE_BLOCK_TELE_SHAPE) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `ds:kexpr list` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[SOURCE_FORMER_PARAMETERS;SOURCE_FORMER_INDICES] THEN
  UNDISCH_TAC `source_mkPis ds(ESort s)=cv_type cv` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[SOURCE_FORMER_PARAMETERS;SOURCE_FORMER_INDICES;SOURCE_PI_BINDERS_MK_SORT;FST;
   SOURCE_TAKE_LENGTH_EQ;LE_ADD;SOURCE_DROP_LENGTH;ADD_SUB2;GSYM SOURCE_MK_PIS_APPEND;SOURCE_TAKE_DROP]);;
let SOURCE_STORED_FORMER_PARAMETERS = prove
 (`!r env np ms cv s. source_checkBlockTele r env np ms=INR(cv,s) ==>
   source_stripPis np(cv_type cv)=SOME(source_formerParameters np cv,source_mkPis(source_formerIndices np cv)(ESort s))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`np:num`;`ms:source_member_shape`;`cv:constant_val`;`s:klevel`]
    SOURCE_STORED_FORMER_TELESCOPE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_MESON_TAC[SOURCE_STRIP_MK_PIS]);;
let source_former_parameters_theorems = [
 "SOURCE_TAKE_DROP",SOURCE_TAKE_DROP;
 "SOURCE_TAKE_LENGTH_EQ",SOURCE_TAKE_LENGTH_EQ;
 "SOURCE_MK_PIS_APPEND",SOURCE_MK_PIS_APPEND;
 "SOURCE_PI_BINDERS_MK_SORT",SOURCE_PI_BINDERS_MK_SORT;
 "SOURCE_STRIP_MK_PIS",SOURCE_STRIP_MK_PIS;
 "SOURCE_STORED_FORMER_TELESCOPE",SOURCE_STORED_FORMER_TELESCOPE;
 "SOURCE_STORED_FORMER_PARAMETERS",SOURCE_STORED_FORMER_PARAMETERS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FORMER PARAMETERS VERIFIED] %s\n%!" name)source_former_parameters_theorems;;
