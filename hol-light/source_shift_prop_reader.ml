(* The fast proposition queries inspect the same stored heads after a depth
   shift. Binder-root annotations are shifted together with the queried term. *)
open Con_leche;;
open Source_prop_read;;
open Source_shift_reader_wrappers;;
let SOURCE_DEPTH_HEAD_TYPE_PW = prove
 (`!env root d e n p. source_headTypePW env(source_depthShift p root)d(source_depthShift p e)n=
   source_headTypePW env root d e n`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_HEAD_TYPE_PW;SOURCE_DEPTH_BINDER_DOM] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_HEAD_TYPE_PW;SOURCE_DEPTH_BINDER_DOM;SOURCE_DEPTH_RESIDUAL_PEEL]) THEN
  STRUCT_CASES_TAC(ISPEC `source_binderDom(d-1-a)root`(cases "option")) THEN
  REWRITE_TAC[SOURCE_OPTION_MAP;SOURCE_DEPTH_RESIDUAL_PEEL]);;
let SOURCE_DEPTH_TYPE_SORT_FVAR = prove
 (`!env root d i ty p. source_typeSortPWGo env(source_depthShift p root)d(source_depthShift p(EFVar i ty))=
   source_typeSortPWGo env root d(EFVar i ty)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_TYPE_SORT_PW_GO;getAppFn;SOURCE_NUM_ARGS] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_TYPE_SORT_PW_GO;getAppFn;SOURCE_NUM_ARGS;SOURCE_HEAD_TYPE_PW;SOURCE_DEPTH_RESIDUAL_PEEL]);;
let SOURCE_DEPTH_TYPE_SORT_BVAR = prove
 (`!env root d i p. source_typeSortPWGo env(source_depthShift p root)d(source_depthShift p(EBVar i))=
   source_typeSortPWGo env root d(EBVar i)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL[`env:kenv`;`root:kexpr`;`d:num`;`EBVar i`;`0`;`p:num`]SOURCE_DEPTH_HEAD_TYPE_PW) THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_TYPE_SORT_PW_GO;getAppFn;SOURCE_NUM_ARGS]);;
let SOURCE_DEPTH_TYPE_SORT_GO = prove
 (`!e env root d p. source_typeSortPWGo env(source_depthShift p root)d(source_depthShift p e)=source_typeSortPWGo env root d e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN
  TRY(MATCH_ACCEPT_TAC SOURCE_DEPTH_TYPE_SORT_FVAR) THEN TRY(MATCH_ACCEPT_TAC SOURCE_DEPTH_TYPE_SORT_BVAR) THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_TYPE_SORT_PW_GO;getAppFn;SOURCE_NUM_ARGS;SOURCE_DEPTH_SHIFT_HEAD;SOURCE_DEPTH_NUM_ARGS] THEN
  ASM_REWRITE_TAC[SOURCE_DEPTH_HEAD_TYPE_PW;SOURCE_HEAD_TYPE_PW]);;
let SOURCE_DEPTH_TYPE_SORT_PW = prove
 (`!env e p. source_typeSortPW env(source_depthShift p e)=source_typeSortPW env e`,
  REWRITE_TAC[SOURCE_TYPE_SORT_PW;SOURCE_DEPTH_TYPE_SORT_GO]);;
let SOURCE_DEPTH_HEAD_PROOF_PW = prove
 (`!env e p. source_headProofPW env(source_depthShift p e)=source_headProofPW env e`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_HEAD_PROOF_PW] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_HEAD_PROOF_PW;SOURCE_DEPTH_TYPE_SORT_PW]));;
let SOURCE_DEPTH_PROOF_PW = prove
 (`!e env p. source_proofPW env(source_depthShift p e)=source_proofPW env e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_PROOF_PW] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_PROOF_PW;SOURCE_HEAD_PROOF_PW;SOURCE_DEPTH_TYPE_SORT_PW]) THEN
  ASM_REWRITE_TAC[SOURCE_HEAD_PROOF_PW]);;
let SOURCE_DEPTH_FAST_PROOF_QUERIES = prove
 (`!env e p. (source_notProofFast env(source_depthShift p e) <=> source_notProofFast env e) /\
   (source_isProofFast env(source_depthShift p e) <=> source_isProofFast env e)`,
  REWRITE_TAC[SOURCE_NOT_PROOF_FAST;SOURCE_IS_PROOF_FAST;SOURCE_DEPTH_PROOF_PW]);;
let source_shift_prop_reader_theorems = [
 "SOURCE_DEPTH_HEAD_TYPE_PW",SOURCE_DEPTH_HEAD_TYPE_PW;
 "SOURCE_DEPTH_TYPE_SORT_FVAR",SOURCE_DEPTH_TYPE_SORT_FVAR;
 "SOURCE_DEPTH_TYPE_SORT_BVAR",SOURCE_DEPTH_TYPE_SORT_BVAR;
 "SOURCE_DEPTH_TYPE_SORT_GO",SOURCE_DEPTH_TYPE_SORT_GO;
 "SOURCE_DEPTH_TYPE_SORT_PW",SOURCE_DEPTH_TYPE_SORT_PW;
 "SOURCE_DEPTH_HEAD_PROOF_PW",SOURCE_DEPTH_HEAD_PROOF_PW;
 "SOURCE_DEPTH_PROOF_PW",SOURCE_DEPTH_PROOF_PW;
 "SOURCE_DEPTH_FAST_PROOF_QUERIES",SOURCE_DEPTH_FAST_PROOF_QUERIES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT PROP READER VERIFIED] %s\n%!" name)source_shift_prop_reader_theorems;;
