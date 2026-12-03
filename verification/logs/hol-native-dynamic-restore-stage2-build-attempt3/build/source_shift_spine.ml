(* Source argument comparison keeps its exact reversed-spine order under
   depth shifting. The option/error verdicts of recursive calls are retained. *)
open Con_leche;;
open Source_quick;;
open Source_shift_calls;;
open Source_hoist_adequacy;;
let SOURCE_DEPTH_DEFEQ_LIST = prove
 (`!xs env r p d ys. source_callsShift env r /\ p<=d /\ ALL(source_frame d)xs /\ ALL(source_frame d)ys ==>
   source_defEqList r env(SUC d)(MAP(source_depthShift p)xs)(MAP(source_depthShift p)ys)=
   source_defEqList r env d xs ys`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:kexpr list`(cases "list")) THEN
  REWRITE_TAC[MAP;SOURCE_DEFEQ_LIST;ALL;NOT_CONS_NIL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a b. source_frame d a /\ source_frame d b ==>
   source_call_defeq r env(SUC d)(source_depthShift p a)(source_depthShift p b)=source_call_defeq r env d a b`
   ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_BINARY_SHIFT];ALL_TAC] THEN
  ASM_SIMP_TAC[]);;
let SOURCE_DEPTH_DEFEQ_SPINE = prove
 (`!env r p d a b. source_callsShift env r /\ p<=d /\ source_frame d a /\ source_frame d b ==>
   source_defeqSpine r env(SUC d)(source_depthShift p a)(source_depthShift p b)=source_defeqSpine r env d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_frame d)(getAppArgs a) /\ ALL(source_frame d)(getAppArgs b)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN;MKAPPN_GETAPP];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_DEFEQ_SPINE;SOURCE_DEPTH_SHIFT_HEAD;SOURCE_DEPTH_SHIFT_ARGS;LENGTH_MAP;MAP_REVERSE] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn a`(cases "kexpr")) THEN STRUCT_CASES_TAC(ISPEC `getAppFn b`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  MATCH_MP_TAC SOURCE_DEPTH_DEFEQ_LIST THEN ASM_REWRITE_TAC[SOURCE_ALL_REVERSE]);;
let source_shift_spine_theorems = [
 "SOURCE_DEPTH_DEFEQ_LIST",SOURCE_DEPTH_DEFEQ_LIST;
 "SOURCE_DEPTH_DEFEQ_SPINE",SOURCE_DEPTH_DEFEQ_SPINE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT SPINE VERIFIED] %s\n%!" name)source_shift_spine_theorems;;
