(* The actual root hole table selects the same stored member for every
   candidate tuple, not only for the installed least carrier. *)
open Con_leche;;
open Source_positivity_root_carrier;;
open Source_stored_group_coverage;;
open Source_stored_group_values;;
open Source_stored_lfp_data;;
open Source_positivity_hole_cases;;
open Source_member_holes;;
let SOURCE_POS_ROOT_HOLE_VALUE = prove
 (`!S D phi ctx params X slot h.
   source_lfpTableShape D /\ source_lfpNames D=source_ctxNames ctx /\
   source_nestHoleAt ctx[]slot=SOME h ==>
   source_lfpMember D(source_keyName(source_holeKey h))<source_lfpMembers D /\
   source_lfpFrame S D phi params X(source_hiAt ctx 0-1-slot)=
    source_lfpHole S D phi params X(source_lfpMember D(source_keyName(source_holeKey h)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxNumParams ctx<=slot` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_HOLE_RANGE];ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[SOURCE_NEST_HOLE_AT;REVERSE;APPEND_NIL;SOURCE_ROOT_HOLES;
    SOURCE_NTH_OPTION_MAP;SOURCE_OPTION_MAP_SOME;ASSUME `source_ctxNumParams ctx<=slot`]
   (ASSUME `source_nestHoleAt ctx[]slot=SOME h`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `n:kname` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_lfpMember D n=slot-source_ctxNumParams ctx` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_MEMBER_AT THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `slot-source_ctxNumParams ctx<source_lfpMembers D` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_LFP_MEMBERS] THEN ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_HOLEKEY;SOURCE_KEYNAME] THEN
  SUBGOAL_THEN `slot=source_ctxNumParams ctx+(slot-source_ctxNumParams ctx)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUB_ADD;ADD_SYM];ALL_TAC] THEN
  SUBGOAL_THEN `source_hiAt ctx 0=source_ctxNumParams ctx+source_lfpMembers D` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_HI_AT;SOURCE_LFP_MEMBERS;ADD_CLAUSES];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_LFP_FRAME;SOURCE_LFP_HOLE] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
   [ASSUME `slot=source_ctxNumParams ctx+(slot-source_ctxNumParams ctx)`] THEN
  MATCH_MP_TAC SOURCE_MEMBER_HOLES_AT THEN ASM_REWRITE_TAC[]);;
let source_positivity_root_hole_values_theorems=["SOURCE_POS_ROOT_HOLE_VALUE",SOURCE_POS_ROOT_HOLE_VALUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY ROOT HOLE VALUES VERIFIED] %s\n%!" name)source_positivity_root_hole_values_theorems;;
