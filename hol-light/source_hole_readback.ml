(* The actual stack readback is stable below the inherited frame. This
   includes annotations: replaceFVars inspects only the free-variable id. *)
open Con_leche;;
open Source_nest_context;;
let SOURCE_REPLACE_FVARS_CONGR_BELOW = prove
 (`!e f g d. (!i. i<d ==> f i=g i) /\ source_fvarRange e<=d ==>
   source_replaceFVars f e=source_replaceFVars g e`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_FVARRANGE;
    UC_MAX_LE;LE_SUC_LT] THEN MESON_TAC[]);;
let SOURCE_NEST_HOLE_IMG_APPEND = prove
 (`!prefix ctx prog i. i<source_hiAt ctx(LENGTH prog) ==>
   source_nestHoleImg ctx(APPEND prefix prog)i=source_nestHoleImg ctx prog i`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[APPEND];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[APPEND;SOURCE_NEST_HOLE_IMG] THEN
  SUBGOAL_THEN `~(i=source_hiAt ctx(LENGTH(APPEND(t:source_nest_hole list)prog)))` ASSUME_TAC THENL
   [SUBGOAL_THEN `source_hiAt ctx(LENGTH(prog:source_nest_hole list))<=
      source_hiAt ctx(LENGTH(APPEND(t:source_nest_hole list)prog))` ASSUME_TAC THENL
     [REWRITE_TAC[SOURCE_HI_AT;LENGTH_APPEND;GSYM ADD_ASSOC;LE_ADD_LCANCEL;LE_ADDR];
      ASM_MESON_TAC[LTE_TRANS;LT_REFL]];
    ASM_SIMP_TAC[]]);;
let SOURCE_NEST_HOLE_REPLACE_APPEND = prove
 (`!e prefix ctx prog. source_fvarRange e<=source_hiAt ctx(LENGTH prog) ==>
   source_replaceFVars(source_nestHoleImg ctx(APPEND prefix prog))e=
    source_replaceFVars(source_nestHoleImg ctx prog)e`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_REPLACE_FVARS_CONGR_BELOW THEN
  EXISTS_TAC `source_hiAt ctx(LENGTH(prog:source_nest_hole list))` THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[SOURCE_NEST_HOLE_IMG_APPEND]);;
let source_hole_readback_theorems=[
 "SOURCE_REPLACE_FVARS_CONGR_BELOW",SOURCE_REPLACE_FVARS_CONGR_BELOW;
 "SOURCE_NEST_HOLE_IMG_APPEND",SOURCE_NEST_HOLE_IMG_APPEND;
 "SOURCE_NEST_HOLE_REPLACE_APPEND",SOURCE_NEST_HOLE_REPLACE_APPEND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE HOLE READBACK VERIFIED] %s\n%!" name)source_hole_readback_theorems;;
