(* Projection result frames and annotation provenance are derived from actual
   table lookup and source replacement order, not supplied per-call oracles. *)
open Con_leche;;
open Source_syntax;;
open Source_constants;;
open Source_inference;;
open Source_nat_reduction;;
open Source_identity_unwrap;;
open Source_bulk_syntax;;
open Source_projection_run;;
let SOURCE_PROJECTION_REVERSE_ALL = prove
 (`!xs P. ALL P(REVERSE(xs:A list)) <=> ALL P xs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[REVERSE;ALL_APPEND;ALL] THEN MESON_TAC[]);;
let SOURCE_PROJECTION_SCOPED = new_definition
 `source_projectionScoped env <=> !n i entry. Env_findProj env n i=SOME entry ==>
   source_fvarRange(source_pe_body entry)=0 /\ source_bvarBound(source_pe_body entry)<=source_pe_numparams entry+1`;;
let SOURCE_BULK_LEAVES_SUB = prove
 (`!vs body e. source_fvarRange body=0 /\ ALL(\v. source_bvarBound v=0)vs /\
   ALL(\v. source_leavesSub v e)vs ==> source_leavesSub(source_instantiateList vs body 0)e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_LEAVES_SUB] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL[`body:kexpr`;`vs:kexpr list`;`0`;`l:num#kexpr`]SOURCE_BULK_LEAVES) THEN
  ASM_SIMP_TAC[SOURCE_ZERO_RANGE_LEAVES;MEM] THEN ASM_MESON_TAC[ALL_MEM;SOURCE_LEAVES_SUB]);;
let SOURCE_PROJECTION_FRAME = prove
 (`!env d sn i e te out. source_projectionScoped env /\ source_frame d e /\ source_frame d te /\
   source_inferProjection env sn i e te=INR out ==> source_frame d out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`env:kenv`;`sn:kname`;`i:num`;`e:kexpr`;`te:kexpr`;`out:kexpr`]SOURCE_PROJECTION_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `us:klevel list`(X_CHOOSE_THEN `entry:proj_entry` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_fvarRange(source_pe_body entry)=0 /\ source_bvarBound(source_pe_body entry)<=source_pe_numparams entry+1`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_PROJECTION_SCOPED];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_TYPE_AT] THEN MATCH_MP_TAC SOURCE_BULK_FRAME THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ALL;SOURCE_PROJECTION_REVERSE_ALL] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_FRAME_MKAPPN;MKAPPN_GETAPP];
    MATCH_MP_TAC SOURCE_ZERO_RANGE_SCOPED THEN ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE];
    REWRITE_TAC[SOURCE_LEAVES_BOUNDED] THEN ASM_SIMP_TAC[SOURCE_ZERO_RANGE_LEAVES;SOURCE_LEVELS_RANGE;MEM];
    ASM_REWRITE_TAC[SOURCE_LEVELS_BOUND;LENGTH;LENGTH_REVERSE] THEN ASM_MESON_TAC[ADD1]]);;
let SOURCE_PROJECTION_LEAVES = prove
 (`!env d sn i e te out. source_projectionScoped env /\ source_frame d e /\ source_frame d te /\
   source_leavesSub te e /\ source_inferProjection env sn i e te=INR out ==> source_leavesSub out e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`env:kenv`;`sn:kname`;`i:num`;`e:kexpr`;`te:kexpr`;`out:kexpr`]SOURCE_PROJECTION_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `us:klevel list`(X_CHOOSE_THEN `entry:proj_entry` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ALL(source_frame d)(getAppArgs te)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN;MKAPPN_GETAPP];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_TYPE_AT] THEN MATCH_MP_TAC SOURCE_BULK_LEAVES_SUB THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_LEVELS_RANGE] THEN ASM_MESON_TAC[SOURCE_PROJECTION_SCOPED];
    REWRITE_TAC[ALL;SOURCE_PROJECTION_REVERSE_ALL] THEN ASM_MESON_TAC[ALL_MEM;SOURCE_FRAME];
    REWRITE_TAC[ALL;SOURCE_PROJECTION_REVERSE_ALL;SOURCE_LEAVES_SUB_REFL] THEN REWRITE_TAC[GSYM ALL_MEM] THEN
    ASM_MESON_TAC[SOURCE_SPINE_ARG_SUB;MKAPPN_GETAPP;SOURCE_LEAVES_SUB_TRANS]]);;
let SOURCE_PROJECTION_FRAMES = prove
 (`!env d sn i e te out. source_projectionScoped env /\ source_frame d e /\ source_frame d te /\
   source_leavesSub te e /\ source_inferProjection env sn i e te=INR out ==>
   source_frame d out /\ source_leavesSub out e`,
  MESON_TAC[SOURCE_PROJECTION_FRAME;SOURCE_PROJECTION_LEAVES]);;
let source_projection_frames_theorems = [
 "SOURCE_PROJECTION_REVERSE_ALL",SOURCE_PROJECTION_REVERSE_ALL;
 "SOURCE_BULK_LEAVES_SUB",SOURCE_BULK_LEAVES_SUB;
 "SOURCE_PROJECTION_FRAME",SOURCE_PROJECTION_FRAME;
 "SOURCE_PROJECTION_LEAVES",SOURCE_PROJECTION_LEAVES;
 "SOURCE_PROJECTION_FRAMES",SOURCE_PROJECTION_FRAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PROJECTION FRAMES VERIFIED] %s\n%!" name)source_projection_frames_theorems;;
