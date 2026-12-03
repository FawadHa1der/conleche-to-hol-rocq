(* Root holes retain their exact member coordinates under every ancestor
   extension. The root restoration equality is supplied by its checker. *)
open Con_leche;;
open Source_block_telescope;;
open Source_member_holes;;
open Source_nest_records;;
open Source_hole_image_lookup;;
open Source_canonical_context;;
open Source_block_shape;;
open Source_recursive_occurrence_slots;;
open Source_nest_context;;
open Source_recursive_root_occurrences;;
open Source_readback_slot;;
open Source_positivity_readback_context;;
open Source_stored_group_coverage;;
open Source_stored_group_values;;
open Source_stored_lfp_data;;
let SOURCE_POS_AMBIENT_ROOT_CARRIER = prove
 (`!S D cval env phi rootPhi ctx prog params dt target slot h.
   source_lfpTableShape D /\ source_lfpNames D=source_ctxNames ctx /\
   source_posReadback S cval env phi ctx[]dt target=
    source_lfpFrame S D rootPhi params(source_lfpCarrier S D rootPhi params) /\
   slot<source_hiAt ctx 0 /\ source_nestHoleAt ctx prog slot=SOME h ==>
   source_posReadback S cval env phi ctx prog dt target(source_hiAt ctx(LENGTH prog)-1-slot)=
    source_lfpHole S D rootPhi params(source_lfpCarrier S D rootPhi params)
     (source_lfpMember D(source_keyName(source_holeKey h)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxNumParams ctx<=slot` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_HOLE_RANGE];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestHoleAt ctx[]slot=SOME h` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_ROOT_LOOKUP];ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[SOURCE_NEST_HOLE_AT;REVERSE;APPEND_NIL;SOURCE_ROOT_HOLES;
    SOURCE_NTH_OPTION_MAP;SOURCE_OPTION_MAP_SOME;ASSUME `source_ctxNumParams ctx<=slot`]
   (ASSUME `source_nestHoleAt ctx[]slot=SOME h`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `n:kname` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_lfpMember D n=slot-source_ctxNumParams ctx` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_MEMBER_AT THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`ctx:source_nest_ctx`;
   `[]:source_nest_hole list`;`prog:source_nest_hole list`;`dt:num`;`target:num->V`;`slot:num`]
    SOURCE_NEST_READBACK_SUFFIX_SLOT) THEN
  ASM_REWRITE_TAC[APPEND_NIL;LENGTH;GSYM SOURCE_POS_READBACK] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[SOURCE_HOLEKEY;SOURCE_KEYNAME;SOURCE_LFP_FRAME;SOURCE_LFP_HOLE] THEN
  SUBGOAL_THEN `slot=source_ctxNumParams ctx+(slot-source_ctxNumParams ctx)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUB_ADD;ADD_SYM];ALL_TAC] THEN
  SUBGOAL_THEN `source_hiAt ctx 0=source_ctxNumParams ctx+source_lfpMembers D` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_HI_AT;SOURCE_LFP_MEMBERS;ADD_CLAUSES];ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)[ASSUME `slot=source_ctxNumParams ctx+(slot-source_ctxNumParams ctx)`] THEN
  MATCH_MP_TAC SOURCE_MEMBER_HOLES_AT THEN
  ASM_REWRITE_TAC[SOURCE_LFP_MEMBERS] THEN ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN]);;
let source_positivity_ambient_root_carrier_theorems=["SOURCE_POS_AMBIENT_ROOT_CARRIER",SOURCE_POS_AMBIENT_ROOT_CARRIER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY AMBIENT ROOT CARRIER VERIFIED] %s\n%!" name)source_positivity_ambient_root_carrier_theorems;;
