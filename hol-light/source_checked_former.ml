(* Actual checked and visible formers receive concrete curried values.
   Both the full raw signature and its universe are extracted from the
   executed block stage, rather than supplied as an installation premise. *)
open Con_leche;;
open Source_curried_former;;
open Source_former_checked;;
let SOURCE_CHECKED_FORMER_VALUE = new_definition
 `source_checkedFormerValue S cval env phi ctx base cv iws fields results m=
   source_curriedFormer S cval env phi ctx base(source_formerParameters(source_ctxNumParams ctx)cv)iws fields results m`;;
let SOURCE_CHECKED_FORMER_RUN = prove
 (`!r env p isRec out cvs p1 ctx hs m cv caps.
   source_checkBlockInds r env p isRec=INR(out,(cvs,p1)) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ m<LENGTH(source_ctxNames ctx) /\
   source_ctxFind ctx(source_getDefault(source_ctxNames ctx)m NAnon)=SOME(CIIndAll cv caps) ==>
   ?ms. MEM ms(source_bs_members p) /\
    source_checkBlockTele r env(source_ctxNumParams ctx)ms=INR(cv,source_formerSort cv) /\
    !phi. Level_eval phi(source_formerSort cv)=Level_eval phi(source_ctxSort ctx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxNumParams ctx=source_bs_nP p /\ source_ctxNames ctx=source_memberNames p1 /\
    source_ctxFind ctx=Env_find out /\ source_ctxSort ctx=source_bs_resSort p1` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_CONTEXT_LAYOUT];ALL_TAC] THEN
  SUBGOAL_THEN `MEM(cv:constant_val)cvs` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMER_LOOKUP];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_BLOCK_MEMBER_SORT]);;
let SOURCE_CHECKED_FORMER_MEMBER = prove
 (`!S cval env phi r p isRec out cvs p1 ctx hs m cv caps base iws fields results.
   SetTheory S /\ source_checkBlockInds r env p isRec=INR(out,(cvs,p1)) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ m<LENGTH(source_ctxNames ctx) /\
   source_ctxFind ctx(source_getDefault(source_ctxNames ctx)m NAnon)=SOME(CIIndAll cv caps) ==>
   st_mem S(source_checkedFormerValue S cval env phi ctx base cv iws fields results m)
    (interp S cval env(cv_type cv)phi base)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?ms. MEM ms(source_bs_members p) /\
    source_checkBlockTele r env(source_ctxNumParams ctx)ms=INR(cv,source_formerSort cv) /\
    !phi. Level_eval phi(source_formerSort cv)=Level_eval phi(source_ctxSort ctx)`
   (X_CHOOSE_THEN `ms:source_member_shape` STRIP_ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_CHECKED_FORMER_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_contextIndices ctx m=source_formerIndices(source_ctxNumParams ctx)cv` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTEXT_FORMER_FOUND];ALL_TAC] THEN
  SUBGOAL_THEN `interp S cval env(cv_type cv)phi base=
   interp S cval env(source_mkPis(source_formerParameters(source_ctxNumParams ctx)cv)
    (source_mkPis(source_contextIndices ctx m)(ESort(source_ctxSort ctx))))phi base` SUBST1_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`source_ctxNumParams ctx`;`ms:source_member_shape`;`cv:constant_val`;
      `source_formerSort cv`] SOURCE_STORED_FORMER_TELESCOPE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `source_mkPis(source_formerParameters(source_ctxNumParams ctx)cv)
     (source_mkPis(source_formerIndices(source_ctxNumParams ctx)cv)(ESort(source_formerSort cv)))=cv_type cv` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[GSYM SOURCE_MK_PIS_APPEND] THEN
    MATCH_MP_TAC SOURCE_MK_PIS_SORT_CONGR THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SOURCE_CHECKED_FORMER_VALUE] THEN MATCH_MP_TAC SOURCE_CURRIED_FORMER_MEMBER THEN ASM_REWRITE_TAC[]]);;
let SOURCE_CHECKED_FORMER_GRADED = prove
 (`!S cval env phi r p isRec out cvs p1 ctx hs m cv caps rho.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_checkBlockInds r env p isRec=INR(out,(cvs,p1)) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ m<LENGTH(source_ctxNames ctx) /\
   source_ctxFind ctx(source_getDefault(source_ctxNames ctx)m NAnon)=SOME(CIIndAll cv caps) ==>
   source_gradedTy S cval env phi rho(cv_type cv)`,
  MESON_TAC[SOURCE_CHECKED_FORMER_RUN;SOURCE_BLOCK_FORMER_TYPE]);;
let source_checked_former_theorems = [
 "SOURCE_CHECKED_FORMER_RUN",SOURCE_CHECKED_FORMER_RUN;
 "SOURCE_CHECKED_FORMER_MEMBER",SOURCE_CHECKED_FORMER_MEMBER;
 "SOURCE_CHECKED_FORMER_GRADED",SOURCE_CHECKED_FORMER_GRADED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CHECKED FORMER VERIFIED] %s\n%!" name)source_checked_former_theorems;;
