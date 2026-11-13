(* The successful source former/constructor/root stages supply support for
   every recorded field, preserving the actual list order and duplicates. *)
open Con_leche;;
open Source_resolution_ctor_rows;;
let SOURCE_SCOPED_FORMER_BINDINGS = prove
 (`!r env p isRec out cvs p1 ctx hs. source_envScoped env /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) ==>
   source_boundVariables(APPEND(source_ctxParams ctx)hs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_envScoped out /\ ALL(\cv. source_closedWithParams(cv_lparams cv)(cv_type cv))cvs` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_BLOCK_INDS_DECL_SCOPE;SOURCE_CHECKED_FORMERS_DECL_SCOPE];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_BLOCK_NEST_BINDINGS THEN MAP_EVERY EXISTS_TAC[`p1:source_block_shape`;`cvs:constant_val list`;`Env_find out`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `ALL(\cv. source_closedWithParams(cv_lparams cv)(cv_type cv))cvs` THEN
    REWRITE_TAC[GSYM ALL_MEM;SOURCE_CLOSED_WITH_PARAMS] THEN MESON_TAC[];
    UNDISCH_TAC `source_envScoped out` THEN REWRITE_TAC[SOURCE_ENV_SCOPED;SOURCE_CONSTANT_SCOPED;SOURCE_CLOSED_WITH_PARAMS] THEN
    MESON_TAC[toConstantVal]]);;
let SOURCE_CHECKED_NONREC_ROWS_RESOLVED = prove
 (`!r env p isRec out cvs p1 cr css sorts.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors cr out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   (!cs c. MEM cs css /\ MEM c cs ==> ALL(source_literalsResolved env)(FST(source_piBinders(cv_type(FST c))))) ==>
   !cs c. MEM cs css /\ MEM c cs ==> source_piDomainsResolved env(cv_type(FST c)) /\
     ~source_piDomsMentionAny(source_memberNames p1)(cv_type(FST c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(source_bs_members p1)=LENGTH(cvs:constant_val list)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
      `cvs:constant_val list`;`p1:source_block_shape`]SOURCE_BLOCK_INDS_NAMES) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SOURCE_BLOCK_MEMBER_NAMES] THEN MESON_TAC[LENGTH_MAP];ALL_TAC] THEN
  SUBGOAL_THEN `(css:((constant_val#num)list)list)=MAP source_ms_ctors(source_bs_members p1)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`cr:source_calls`;`out:kenv`;`out:kenv`;`p1:source_block_shape`;`cvs:constant_val list`;
      `(css:((constant_val#num)list)list,sorts:((klevel list)list)list)`]SOURCE_CHECKED_CTOR_ROWS) THEN ASM_REWRITE_TAC[FST];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(ALL(\c. source_checkConstantVal cr out(FST c)=INR T))(css:((constant_val#num)list)list)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_zip(source_bs_members p1)(cvs:constant_val list)`;`cr:source_calls`;`out:kenv`;`out:kenv`;`p1:source_block_shape`;
      `(css:((constant_val#num)list)list,sorts:((klevel list)list)list)`]SOURCE_BLOCK_CTORS_VALIDATED) THEN ASM_REWRITE_TAC[FST];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC[`cs:(constant_val#num)list`;`c:constant_val#num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?ms. MEM ms(source_bs_members p1) /\ MEM(c:constant_val#num)(source_ms_ctors ms)`
    (X_CHOOSE_THEN `ms:source_member_shape` STRIP_ASSUME_TAC) THENL
   [UNDISCH_TAC `MEM(cs:(constant_val#num)list)css` THEN ASM_REWRITE_TAC[MEM_MAP] THEN
    DISCH_THEN(X_CHOOSE_THEN `ms:source_member_shape` STRIP_ASSUME_TAC) THEN EXISTS_TAC `ms:source_member_shape` THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_checkConstantVal cr out(FST(c:constant_val#num))=INR T` ASSUME_TAC THENL
   [UNDISCH_TAC `ALL(ALL(\c. source_checkConstantVal cr out(FST c)=INR T))(css:((constant_val#num)list)list)` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[];ALL_TAC] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CHECKED_NONREC_DOMAINS_RESOLVED THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;
     `cr:source_calls`;`ms:source_member_shape`;`SND(c:constant_val#num)`] THEN ASM_REWRITE_TAC[PAIR] THEN ASM_MESON_TAC[];
    MP_TAC(SPECL[`p1:source_block_shape`;`ms:source_member_shape`;`FST(c:constant_val#num)`;`SND(c:constant_val#num)`]
      SOURCE_NONREC_CTOR_DOMAINS) THEN ASM_REWRITE_TAC[PAIR]]);;
let SOURCE_ACCEPTED_NONREC_ROOT_RESOLVES = prove
 (`!S cval env r p isRec out cvs p1 ctx hs cr css sorts mode outs st.
   source_envScoped env /\ source_storedResolved env env /\ source_resolutionProjections env env /\ source_resolutionInstalledHeads env env /\
   source_natCertified S cval env /\ source_wfCertified S cval env /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   ~source_blockRawRec p1 /\ source_checkBlockCtors cr out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   (!cs c. MEM cs css /\ MEM c cs ==> ALL(source_literalsResolved env)(FST(source_piBinders(cv_type(FST c))))) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(outs,st) ==>
   ALL2(ALL2(\c q. ALL(source_constsResolve env)(source_readCtorFields(source_hiAt ctx 0)(SND c)(SND q))))css outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_NONREC_ROOT_FIELDS_RESOLVES THEN
  MAP_EVERY EXISTS_TAC[`source_core mode`;`out:kenv`;`hs:kexpr list`;`source_emptyNestState`;`st:source_nest_state`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_CORE] THEN ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_RESOLVING_KNOT];
    SUBGOAL_THEN `source_ctxNames ctx=source_memberNames p1` SUBST1_TAC THENL
     [ASM_MESON_TAC[SOURCE_BLOCK_CONTEXT_GEOMETRY];ASM_MESON_TAC[SOURCE_CHECKED_NONREC_ROWS_RESOLVED]];
    ASM_MESON_TAC[SOURCE_ACCEPTED_BLOCK_CONTEXT_RESOLVES];
    ASM_MESON_TAC[SOURCE_SCOPED_FORMER_BINDINGS]]);;
let source_resolution_root_theorems=[
 "SOURCE_SCOPED_FORMER_BINDINGS",SOURCE_SCOPED_FORMER_BINDINGS;
 "SOURCE_CHECKED_NONREC_ROWS_RESOLVED",SOURCE_CHECKED_NONREC_ROWS_RESOLVED;
 "SOURCE_ACCEPTED_NONREC_ROOT_RESOLVES",SOURCE_ACCEPTED_NONREC_ROOT_RESOLVES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION ROOT VERIFIED] %s\n%!" name)source_resolution_root_theorems;;
