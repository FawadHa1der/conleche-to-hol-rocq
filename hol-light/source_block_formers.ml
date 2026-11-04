(* Complete former checking and agreement, with all formers installed together. *)
open Con_leche;;
open Level_compare;;
open Source_inference;;
open Source_quick;;
open Source_declaration_checks;;
open Source_block_shape;;
open Source_block_metadata;;
open Source_block_telescope;;
let SOURCE_CHECK_BLOCK_TELE = new_definition
 `source_checkBlockTele r env np ms=
   source_bind(source_checkConstantVal r env(source_ms_cvT ms))(\unused.
   source_bind(source_checkSumTele r env(source_ms_cvT ms)(np+source_ms_nIdx ms)(source_ms_cvT ms))(\q.
   source_bind(source_unwrap SourceInternal SourceFormerTelescope(source_stripPis(np+source_ms_nIdx ms)(cv_type(FST q))))(\t.
   source_bind(source_guard(SND t=ESort(SND q))SourceInternal SourceFormerSort)(\unused. INR q))))`;;
let SOURCE_CHECK_BLOCK_TELES = new_recursive_definition list_RECURSION
 `(!r env np. source_checkBlockTeles r env np []=INR []) /\
  (!ms rest r env np. source_checkBlockTeles r env np(CONS ms rest)=
   source_bind(source_checkBlockTele r env np ms)(\q.
   source_bind(source_checkBlockTeles r env np rest)(\qs. INR(CONS q qs))))`;;
let SOURCE_CHECK_BLOCK_AGREE = new_recursive_definition list_RECURSION
 `(!r env np cv0 s0. source_checkBlockAgree r env np cv0 s0 []=INR T) /\
  (!q rest r env np cv0 s0. source_checkBlockAgree r env np cv0 s0(CONS q rest)=
   source_bind(source_unwrap SourceInternal SourceFormerTelescope(source_openPisAtFvars np(cv_type cv0)0))(\tq0.
   source_bind(source_unwrap SourceInvalid SourceParameterMismatch(source_openPisAtFvars np(cv_type(FST q))0))(\tq.
   source_bind(source_guard(LENGTH(FST tq)=LENGTH(FST tq0))SourceInvalid SourceParameterMismatch)(\unused.
   source_bind(source_checkDomsAt r env SourceInvalid 0(FST tq)(MAP source_fvarTypeD(FST tq0))np)(\unused.
   source_bind(source_liftFueled SourceUniverseMismatch(uc_equiv(SND q)s0))(\eq.
   source_bind(source_guard eq SourceInvalid SourceUniverseMismatch)(\unused.
    source_checkBlockAgree r env np cv0 s0 rest)))))))`;;
let SOURCE_CHECK_BLOCK_INDS = new_definition
 `source_checkBlockInds r env p isRec=match source_bs_members p with
  [] -> source_fail SourceInternal SourceNoFormer
  | CONS ms0 rest -> source_bind(source_checkBlockTele r env(source_bs_nP p)ms0)(\q.
    source_bind(source_checkBlockTeles r env(source_bs_nP p)rest)(\qs.
    source_bind(source_checkBlockAgree r env(source_bs_nP p)(FST q)(SND q)qs)(\unused.
    let p1=source_blockWithSort p(SND q) in let cvs=CONS(FST q)(MAP FST qs) in
    INR(source_consBlockInds p1 isRec cvs 0 env,(cvs,p1)))))`;;
let SOURCE_CHECK_CONSTANT_UNIT = prove
 (`!r env cv x. source_checkConstantVal r env cv=INR x ==> x=T`,
  REWRITE_TAC[SOURCE_CHECK_CONSTANT;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_BLOCK_TELE_RUN = prove
 (`!r env np ms q. source_checkBlockTele r env np ms=INR q <=>
   source_checkConstantVal r env(source_ms_cvT ms)=INR T /\
   source_checkSumTele r env(source_ms_cvT ms)(np+source_ms_nIdx ms)(source_ms_cvT ms)=INR q /\
   ?ds. source_stripPis(np+source_ms_nIdx ms)(cv_type(FST q))=SOME(ds,ESort(SND q))`,
  REWRITE_TAC[FORALL_PAIR_THM;SOURCE_CHECK_BLOCK_TELE;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN;injectivity "sum";EXISTS_PAIR_THM;FST;SND;PAIR_EQ] THEN
  MESON_TAC[SOURCE_CHECK_CONSTANT_UNIT]);;
let SOURCE_BLOCK_TELE_SHAPE = prove
 (`!r env np ms cv s. source_checkBlockTele r env np ms=INR(cv,s) ==>
   ?ds. LENGTH ds=np+source_ms_nIdx ms /\ source_mkPis ds(ESort s)=cv_type cv`,
  REWRITE_TAC[SOURCE_BLOCK_TELE_RUN;FST;SND] THEN MESON_TAC[SOURCE_STRIP_PIS_REBUILD]);;
let SOURCE_BLOCK_TELES_LENGTH = prove
 (`!members r env np qs. source_checkBlockTeles r env np members=INR qs ==> LENGTH qs=LENGTH members`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_TELES;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  ASM_MESON_TAC[LENGTH]);;
let SOURCE_BLOCK_AGREE_SORTS = prove
 (`!qs r env np cv0 s0. source_checkBlockAgree r env np cv0 s0 qs=INR T ==>
   ALL(\q. uc_equiv(SND q)s0=SOME T)qs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_AGREE;ALL;SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[SOURCE_LIFT_FUELED_TRUE]);;
let SOURCE_BLOCK_AGREE_UNIT = prove
 (`!qs r env np cv0 s0 x. source_checkBlockAgree r env np cv0 s0 qs=INR x ==> x=T`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_AGREE;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_BLOCK_INDS_RUN = prove
 (`!r env p isRec out cvs p1. source_checkBlockInds r env p isRec=INR(out,(cvs,p1)) <=>
   ?ms rest q qs. source_bs_members p=CONS ms rest /\
    source_checkBlockTele r env(source_bs_nP p)ms=INR q /\
    source_checkBlockTeles r env(source_bs_nP p)rest=INR qs /\
    source_checkBlockAgree r env(source_bs_nP p)(FST q)(SND q)qs=INR T /\
    p1=source_blockWithSort p(SND q) /\ cvs=CONS(FST q)(MAP FST qs) /\
    out=source_consBlockInds p1 isRec cvs 0 env`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_INDS] THEN
  STRUCT_CASES_TAC(ISPEC `source_bs_members p`(cases "list")) THEN
  ASM_REWRITE_TAC[SOURCE_FAIL;distinctness "sum";distinctness "list";injectivity "list";
    SOURCE_BIND_SUCCESS;LET_DEF;LET_END_DEF;injectivity "sum";PAIR_EQ] THEN
  MESON_TAC[SOURCE_BLOCK_AGREE_UNIT]);;
let SOURCE_BLOCK_INDS_TABLES = prove
 (`!r env p isRec out cvs p1. source_checkBlockInds r env p isRec=INR(out,(cvs,p1)) ==> env_tables out=env_tables env`,
  REWRITE_TAC[SOURCE_BLOCK_INDS_RUN] THEN MESON_TAC[SOURCE_CONS_BLOCK_INDS_TABLES]);;
let source_block_formers_theorems = [
 "SOURCE_BLOCK_AGREE_UNIT",SOURCE_BLOCK_AGREE_UNIT;
 "SOURCE_CHECK_CONSTANT_UNIT",SOURCE_CHECK_CONSTANT_UNIT;
 "SOURCE_BLOCK_TELE_RUN",SOURCE_BLOCK_TELE_RUN;
 "SOURCE_BLOCK_TELE_SHAPE",SOURCE_BLOCK_TELE_SHAPE;
 "SOURCE_BLOCK_TELES_LENGTH",SOURCE_BLOCK_TELES_LENGTH;
 "SOURCE_BLOCK_AGREE_SORTS",SOURCE_BLOCK_AGREE_SORTS;
 "SOURCE_BLOCK_INDS_RUN",SOURCE_BLOCK_INDS_RUN;
 "SOURCE_BLOCK_INDS_TABLES",SOURCE_BLOCK_INDS_TABLES];;
let () = List.iter(fun(name,th) -> if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BLOCK FORMERS VERIFIED] %s\n%!" name)source_block_formers_theorems;;
