(* The installed unitlike flag selects exactly one zero-field constructor.
   Successful record correspondence supplies the matching output row. *)
open Con_leche;;
open Source_recorded_unitlike;;
let SOURCE_ALL2_SINGLE_OUTPUT = prove
 (`!P:A->B->bool. !c outs. ALL2 P[c]outs ==> ?q. outs=[q]`,
  REPEAT GEN_TAC THEN DISJ_CASES_THEN2 SUBST1_TAC(X_CHOOSE_THEN `q:B`(X_CHOOSE_THEN `rest:B list` SUBST1_TAC))(ISPEC `outs:B list`(cases "list")) THEN
  REWRITE_TAC[ALL2] THEN STRUCT_CASES_TAC(ISPEC `rest:B list`(cases "list")) THEN
  REWRITE_TAC[ALL2] THEN MESON_TAC[]);;
let SOURCE_RECORDED_UNITLIKE_ROW = prove
 (`!p isRec cs outs m d lo hi. caps_unitlike(source_blockCapsAt p m isRec) /\
   cs m=source_ms_ctors(source_blockMemberAt p m) /\ ALL2(source_ctorRecordClosed d lo hi)(cs m)(outs m) ==>
   ?cv q. cs m=[cv,0] /\ outs m=[q]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?cv. source_ms_ctors(source_blockMemberAt p m)=[cv,0]`
    (X_CHOOSE_THEN `cv:constant_val` ASSUME_TAC) THENL [ASM_MESON_TAC[SOURCE_BLOCK_CAPS_UNITLIKE];ALL_TAC] THEN
  EXISTS_TAC `cv:constant_val` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL[`source_ctorRecordClosed d lo hi`;`(cv:constant_val,0)`;`(outs:num->(source_nest_kind list#kexpr)list)m`]SOURCE_ALL2_SINGLE_OUTPUT) THEN ASM_MESON_TAC[]);;
let SOURCE_CHECKED_UNITLIKE_LAYOUT = prove
 (`!r env p isRec out cvs p1 ctx hs m cv.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ source_nthOption cvs m=SOME cv /\
   caps_unitlike(source_blockCapsAt p1 m isRec) ==>
   m<LENGTH(source_ctxNames ctx) /\ source_contextIndices ctx m=[] /\
   LENGTH(source_formerParameters(source_ctxNumParams ctx)cv)=caps_unitParams(source_blockCapsAt p1 m isRec)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `m<LENGTH(source_ctxNames ctx) /\
    source_ctxFind ctx(source_getDefault(source_ctxNames ctx)m NAnon)=SOME(CIIndAll cv(source_blockCapsAt p1 m isRec))`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACCEPTED_CONTEXT_POSITION];ALL_TAC] THEN
  SUBGOAL_THEN `source_contextIndices ctx m=[] /\ caps_unitParams(source_blockCapsAt p1 m isRec)=source_ctxNumParams ctx`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACCEPTED_UNITLIKE_CONTEXT];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?ms. MEM ms(source_bs_members p) /\
    source_checkBlockTele r env(source_ctxNumParams ctx)ms=INR(cv,source_formerSort cv) /\
    !phi. Level_eval phi(source_formerSort cv)=Level_eval phi(source_ctxSort ctx)`
    (X_CHOOSE_THEN `ms:source_member_shape` STRIP_ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_CHECKED_FORMER_RUN];ASM_MESON_TAC[SOURCE_STORED_FORMER_TELESCOPE]]);;
let source_recorded_unitlike_shape_theorems=[
 "SOURCE_ALL2_SINGLE_OUTPUT",SOURCE_ALL2_SINGLE_OUTPUT;
 "SOURCE_RECORDED_UNITLIKE_ROW",SOURCE_RECORDED_UNITLIKE_ROW;
 "SOURCE_CHECKED_UNITLIKE_LAYOUT",SOURCE_CHECKED_UNITLIKE_LAYOUT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECORDED UNITLIKE SHAPE VERIFIED] %s\n%!" name)source_recorded_unitlike_shape_theorems;;
