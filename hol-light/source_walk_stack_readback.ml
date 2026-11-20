(* The actual walk-stack truncation preserves the call site's parameter
   readback, whether the key is root-scoped or uses inherited holes. *)
open Con_leche;;
open Source_hole_readback;;
open Source_nest_frames;;
let SOURCE_WALK_STACK_ARGUMENT_BOUND = prove
 (`!ctx prog ds. ALL(\e. source_fvarRange e<=source_hiAt ctx(LENGTH prog))ds ==>
   ALL(\e. source_fvarRange e<=source_hiAt ctx(LENGTH(source_nestWalkStack ctx prog ds)))ds`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_WALK_STACK] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[LENGTH] THEN
  ASM_MESON_TAC[SOURCE_ROOT_PARAMS]);;
let SOURCE_WALK_STACK_READBACK = prove
 (`!ctx prog ds prefix. ALL(\e. source_fvarRange e<=source_hiAt ctx(LENGTH prog))ds ==>
   MAP(source_replaceFVars(source_nestHoleImg ctx(APPEND prefix(source_nestWalkStack ctx prog ds))))ds=
    MAP(source_replaceFVars(source_nestHoleImg ctx prog))ds`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_NEST_WALK_STACK] THEN
  COND_CASES_TAC THENL
   [UNDISCH_TAC `source_rootParams ctx ds` THEN REWRITE_TAC[SOURCE_ROOT_PARAMS] THEN DISCH_TAC THEN
    MATCH_MP_TAC MAP_EQ THEN BETA_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN
    SUBGOAL_THEN `source_fvarRange e<=source_hiAt ctx 0` ASSUME_TAC THENL
     [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
    MP_TAC(SPECL[`e:kexpr`;`prefix:source_nest_hole list`;`ctx:source_nest_ctx`;`[]:source_nest_hole list`]
     SOURCE_NEST_HOLE_REPLACE_APPEND) THEN
    MP_TAC(SPECL[`e:kexpr`;`prog:source_nest_hole list`;`ctx:source_nest_ctx`;`[]:source_nest_hole list`]
     SOURCE_NEST_HOLE_REPLACE_APPEND) THEN ASM_REWRITE_TAC[LENGTH;APPEND_NIL] THEN MESON_TAC[];
    MATCH_MP_TAC MAP_EQ THEN BETA_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN
    MATCH_MP_TAC SOURCE_NEST_HOLE_REPLACE_APPEND THEN ASM_MESON_TAC[ALL_MEM]]);;
let SOURCE_NEST_CTOR_ARGS_READBACK = prove
 (`!ctx prog ds prefix hi us cv nds body.
   ALL(\e. source_fvarRange e<=source_hiAt ctx(LENGTH prog))ds ==>
   source_nfArgs(source_nestCtorNf ctx(APPEND prefix(source_nestWalkStack ctx prog ds))hi us ds cv nds body)=
    MAP(source_replaceFVars(source_nestHoleImg ctx prog))ds`,
  REWRITE_TAC[SOURCE_NEST_CTOR_NF;SOURCE_NFARGS] THEN
  MESON_TAC[SOURCE_WALK_STACK_READBACK]);;
let source_walk_stack_readback_theorems=[
 "SOURCE_WALK_STACK_ARGUMENT_BOUND",SOURCE_WALK_STACK_ARGUMENT_BOUND;
 "SOURCE_WALK_STACK_READBACK",SOURCE_WALK_STACK_READBACK;
 "SOURCE_NEST_CTOR_ARGS_READBACK",SOURCE_NEST_CTOR_ARGS_READBACK];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE WALK STACK READBACK VERIFIED] %s\n%!" name)source_walk_stack_readback_theorems;;
