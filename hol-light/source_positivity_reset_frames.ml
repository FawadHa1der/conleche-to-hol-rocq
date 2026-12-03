(* Cache reuse really drops the enclosing stack. These equations preserve
   the concrete root valuation and its off-hole agreement under that drop. *)
open Con_leche;;
open Source_positivity_readback_context;;
open Source_readback_frame_stack;;
open Source_recursive_frame_shift;;
open Source_hole_assignments;;
open Source_hole_frames;;
let SOURCE_DROP_FRAME_SUC_PUSH = prove
 (`!n y rho. source_dropFrame(SUC n)(vpush y rho)=source_dropFrame n rho`,
  REWRITE_TAC[FUN_EQ_THM;SOURCE_DROP_FRAME;ADD_CLAUSES;vpush]);;
let SOURCE_POS_READBACK_DROP = prove
 (`!prog S cval env phi ctx dt target.
   source_dropFrame(LENGTH prog)(source_posReadback S cval env phi ctx prog dt target)=
    source_posReadback S cval env phi ctx[]dt target`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LENGTH;FUN_EQ_THM;SOURCE_DROP_FRAME;ADD_CLAUSES];
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_POS_READBACK;SOURCE_NEST_READBACK_FRAME_CONS] THEN
    REWRITE_TAC[LENGTH;SOURCE_DROP_FRAME_SUC_PUSH] THEN ASM_REWRITE_TAC[GSYM SOURCE_POS_READBACK] THEN REWRITE_TAC[SOURCE_POS_READBACK;LENGTH]]);;
let SOURCE_CLOSED_HOLES_DROP_AGREE = prove
 (`!np hi n sigma tau. np<=hi /\
   source_agreeOff(source_closedHoles(hi+n)np(hi+n))sigma tau ==>
   source_agreeOff(source_closedHoles hi np hi)(source_dropFrame n sigma)(source_dropFrame n tau)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC `np<=hi` THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC o REWRITE_RULE[LE_EXISTS]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ADD_ASSOC;SOURCE_CLOSED_HOLES_PREFIX;SOURCE_AGREE_OFF]) THEN
  REWRITE_TAC[SOURCE_CLOSED_HOLES_PREFIX;SOURCE_AGREE_OFF;SOURCE_DROP_FRAME] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[LT_ADD_RCANCEL]);;
let source_positivity_reset_frames_theorems=[
 "SOURCE_DROP_FRAME_SUC_PUSH",SOURCE_DROP_FRAME_SUC_PUSH;
 "SOURCE_POS_READBACK_DROP",SOURCE_POS_READBACK_DROP;
 "SOURCE_CLOSED_HOLES_DROP_AGREE",SOURCE_CLOSED_HOLES_DROP_AGREE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY RESET FRAMES VERIFIED] %s\n%!" name)source_positivity_reset_frames_theorems;;
