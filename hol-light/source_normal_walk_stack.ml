(* Resetting the source's active stack for root parameters preserves both
   the expression frame and the closed restoration images. *)
open Con_leche;;
open Source_nested_image_closure;;
open Source_checked_prefix_frames;;
let SOURCE_NEST_WALK_PARAMETER_FRAMES = prove
 (`!ctx prog ds. ALL(source_frame(source_hiAt ctx(LENGTH prog)))ds ==>
   ALL(source_frame(source_hiAt ctx(LENGTH(source_nestWalkStack ctx prog ds))))ds`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_NEST_WALK_STACK] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[LENGTH] THEN
  UNDISCH_TAC `source_rootParams ctx ds` THEN REWRITE_TAC[SOURCE_ROOT_PARAMS] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_FRAME] THEN ASM_MESON_TAC[ALL_MEM;SOURCE_FRAME;SOURCE_WSCOPED_RANGE_TIGHTEN]);;
let SOURCE_NEST_STACK_PARAMS_CLOSED = prove
 (`!ctx prog ds. source_nestStackClosed prog /\ ALL(source_frame(source_hiAt ctx(LENGTH prog)))ds ==>
   source_nestStackClosed(source_nestWalkStack ctx prog ds) /\ ALL(\e. source_bvarBound e=0)ds`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_WALK_STACK_CLOSED];
    UNDISCH_TAC `ALL(source_frame(source_hiAt ctx(LENGTH(prog:source_nest_hole list))))ds` THEN
    MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[SOURCE_FRAME] THEN MESON_TAC[]]);;
let source_normal_walk_stack_theorems=[
 "SOURCE_NEST_WALK_PARAMETER_FRAMES",SOURCE_NEST_WALK_PARAMETER_FRAMES;
 "SOURCE_NEST_STACK_PARAMS_CLOSED",SOURCE_NEST_STACK_PARAMS_CLOSED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NORMAL WALK STACK VERIFIED] %s\n%!" name)source_normal_walk_stack_theorems;;
