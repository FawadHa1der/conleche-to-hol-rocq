(* Exact unitlike flags attached by the source installer agree with the
   checked former's parameter and index telescope. *)
open Con_leche;;
open Source_former_items;;
open Source_former_positions;;
let SOURCE_BLOCK_CAPS_UNITLIKE = prove
 (`!p j isRec. caps_unitlike(source_blockCapsAt p j isRec) ==>
   ~isRec /\ source_ms_nIdx(source_blockMemberAt p j)=0 /\
   caps_unitParams(source_blockCapsAt p j isRec)=source_bs_nP p /\
   ?cv. source_ms_ctors(source_blockMemberAt p j)=[cv,0]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BLOCK_CAPS;LET_DEF;LET_END_DEF] THEN
  DISJ_CASES_THEN2 SUBST1_TAC
   (X_CHOOSE_THEN `c:constant_val#num`(X_CHOOSE_THEN `cs:(constant_val#num)list` SUBST1_TAC))
   (ISPEC `source_ms_ctors(source_blockMemberAt p j)`(cases "list")) THENL
   [REWRITE_TAC[caps_unitlike];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `cs:(constant_val#num)list`(cases "list")) THEN
  REWRITE_TAC[caps_unitlike;caps_unitParams] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `FST(c:constant_val#num)` THEN ASM_MESON_TAC[PAIR]);;
let SOURCE_ACCEPTED_UNITLIKE_INDICES = prove
 (`!r env p isRec out cvs p1 j cv. source_checkBlockInds r env p isRec=INR(out,(cvs,p1)) /\
   source_nthOption cvs j=SOME cv /\ caps_unitlike(source_blockCapsAt p1 j isRec) ==>
   source_formerIndices(source_bs_nP p1)cv=[]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(source_formerIndices(source_bs_nP p1)cv)=0` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_INDEX_LENGTH;SOURCE_BLOCK_CAPS_UNITLIKE];
    ASM_MESON_TAC[LENGTH_EQ_NIL]]);;
let SOURCE_ACCEPTED_UNITLIKE_CONTEXT = prove
 (`!r env p isRec out cvs p1 ctx hs j cv. source_checkBlockInds r env p isRec=INR(out,(cvs,p1)) /\
   source_nameNodup(source_memberNames p) /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_nthOption cvs j=SOME cv /\ caps_unitlike(source_blockCapsAt p1 j isRec) ==>
   source_contextIndices ctx j=[] /\
   caps_unitParams(source_blockCapsAt p1 j isRec)=source_ctxNumParams ctx`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxFind ctx(source_getDefault(source_ctxNames ctx)j NAnon)=SOME(CIIndAll cv(source_blockCapsAt p1 j isRec))`
   ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACCEPTED_CONTEXT_POSITION];ALL_TAC] THEN
  SUBGOAL_THEN `source_bs_nP p1=source_bs_nP p /\ source_ctxNumParams ctx=source_bs_nP p`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_BLOCK_INDS_PARAMETER_COUNT;SOURCE_ACCEPTED_CONTEXT_LAYOUT];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_CONTEXT_FORMER_FOUND;SOURCE_ACCEPTED_UNITLIKE_INDICES;SOURCE_BLOCK_CAPS_UNITLIKE]);;
let source_unitlike_shape_theorems = [
 "SOURCE_BLOCK_CAPS_UNITLIKE",SOURCE_BLOCK_CAPS_UNITLIKE;
 "SOURCE_ACCEPTED_UNITLIKE_INDICES",SOURCE_ACCEPTED_UNITLIKE_INDICES;
 "SOURCE_ACCEPTED_UNITLIKE_CONTEXT",SOURCE_ACCEPTED_UNITLIKE_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE UNITLIKE SHAPE VERIFIED] %s\n%!" name)source_unitlike_shape_theorems;;
