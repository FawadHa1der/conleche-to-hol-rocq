(* Successful class selection is an exact filter.  The converse retains
   the executed comparison; semantic equality alone is not a selection
   certificate, and repeated records/classes remain allowed. *)
open Con_leche;;
open Source_target_params;;
let SOURCE_TARGET_MAJOR_NFS_MEMBER = prove
 (`!tbl r env p tys pfvs us ds ctors out.
   source_targetMajorNfs r env p tys pfvs us ds(ctors:(constant_val#num)list)tbl=INR out ==>
   !e. MEM e out <=> MEM e tbl /\
    EX(\c. cv_name(FST c)=source_nfCtor e)ctors /\
    source_targetClassMatch r env p tys pfvs us ds(source_nfLevels e)(source_nfArgs e)=INR T`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_TARGET_MAJOR_NFS;SOURCE_BIND_SUCCESS;injectivity "sum"] THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[MEM];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN POP_ASSUM MP_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_BIND_SUCCESS;injectivity "sum"] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in
   if b=`out:source_nest_ctor_nf list` then SUBST_ALL_TAC(SYM th) else failwith "normal output") THEN
  FIRST_X_ASSUM(fun th->if is_forall(concl th) then
   ASSUME_TAC(MATCH_MP(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`pfvs:kexpr list`;
    `us:klevel list`;`ds:kexpr list`;`ctors:(constant_val#num)list`;`x:source_nest_ctor_nf list`]th)
    (ASSUME `source_targetMajorNfs r env p tys pfvs us ds(ctors:(constant_val#num)list)t=INR x`))
   else failwith "filter induction") THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[MEM]) THEN GEN_TAC THEN
  ASM_CASES_TAC `(e:source_nest_ctor_nf)=h` THEN ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[MEM;injectivity "sum"]);;
let source_target_major_nfs_member_theorems=[
 "SOURCE_TARGET_MAJOR_NFS_MEMBER",SOURCE_TARGET_MAJOR_NFS_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE TARGET MAJOR NFS MEMBER VERIFIED] %s\n%!" name)source_target_major_nfs_member_theorems;;
