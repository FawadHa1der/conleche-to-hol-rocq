(* Actual owner origins determine the exact source-prefix projection of
   the readback valuation; no equality of unrelated frames is assumed. *)
open Con_leche;;
open Source_positivity_readback_context;;
open Source_positivity_reset_frames;;
open Source_readback_frame_stack;;
open Source_recursive_frame_shift;;
open Source_positivity_owner_frame;;
open Source_positivity_owner_hole;;
open Source_nest_records;;
let SOURCE_POS_READBACK_DROP_PREFIX = prove
 (`!prefix S cval env phi ctx prog dt target.
   source_dropFrame(LENGTH prefix)(source_posReadback S cval env phi ctx(APPEND prefix prog)dt target)=
   source_posReadback S cval env phi ctx prog dt target`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[APPEND;LENGTH;FUN_EQ_THM;SOURCE_DROP_FRAME;ADD_CLAUSES];
    REPEAT GEN_TAC THEN REWRITE_TAC[APPEND] THEN
    REWRITE_TAC[SOURCE_POS_READBACK;SOURCE_NEST_READBACK_FRAME_CONS] THEN
    REWRITE_TAC[LENGTH;SOURCE_DROP_FRAME_SUC_PUSH] THEN
    ASM_REWRITE_TAC[GSYM SOURCE_POS_READBACK] THEN REWRITE_TAC[SOURCE_POS_READBACK;LENGTH]]);;
let SOURCE_POS_STACK_PREFIX_HI = prove
 (`!ctx prefix prog. source_hiAt ctx(LENGTH(APPEND prefix prog))=
   source_hiAt ctx(LENGTH prog)+LENGTH prefix`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_HI_AT;LENGTH_APPEND;GSYM ADD_ASSOC] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN MATCH_ACCEPT_TAC ADD_SYM);;
let SOURCE_POS_OWNER_READBACK_PREFIX = prove
 (`!S cval env phi ctx roots rows b i owner dt target.
   source_posOwnerOrigin roots ctx rows b i owner ==>
   ?k. source_hiAt ctx(LENGTH(source_posAnc(source_posIndexedNode rows b)))=
     source_hiAt ctx(LENGTH(source_posAnc(source_posIndexedNode rows owner)))+k /\
    source_dropFrame k(source_posReadback S cval env phi ctx(source_posAnc(source_posIndexedNode rows b))dt target)=
     source_posReadback S cval env phi ctx(source_posAnc(source_posIndexedNode rows owner))dt target`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_POS_OWNER_ORIGIN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_posAnc(source_posIndexedNode rows b)=
   APPEND(APPEND prefix(REVERSE(source_posNewHoles ctx(source_posIndexedNode rows owner))))
    (source_posAnc(source_posIndexedNode rows owner))` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `source_posAnc(source_posIndexedNode rows b)=APPEND prefix(source_posExtendedStack ctx(source_posIndexedNode rows owner))`;
     SOURCE_POS_EXTENDED_STACK_NEWS;APPEND_ASSOC];ALL_TAC] THEN
  EXISTS_TAC `LENGTH(APPEND(prefix:source_nest_hole list)(REVERSE(source_posNewHoles ctx(source_posIndexedNode rows owner))))` THEN
  REWRITE_TAC[ASSUME `source_posAnc(source_posIndexedNode rows b)=
   APPEND(APPEND prefix(REVERSE(source_posNewHoles ctx(source_posIndexedNode rows owner))))
    (source_posAnc(source_posIndexedNode rows owner))`;
   SOURCE_POS_STACK_PREFIX_HI;SOURCE_POS_READBACK_DROP_PREFIX]);;
let source_positivity_owner_prefix_readback_theorems=[
 "SOURCE_POS_READBACK_DROP_PREFIX",SOURCE_POS_READBACK_DROP_PREFIX;
 "SOURCE_POS_STACK_PREFIX_HI",SOURCE_POS_STACK_PREFIX_HI;
 "SOURCE_POS_OWNER_READBACK_PREFIX",SOURCE_POS_OWNER_READBACK_PREFIX];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY OWNER PREFIX READBACK VERIFIED] %s\n%!" name)source_positivity_owner_prefix_readback_theorems;;
