(* An ordinary field contains no active placeholders. Restoring the actual
   hole map therefore leaves it unchanged and cannot invent a root name. *)
open Con_leche;;
open Source_restored_product_arity;;
open Source_ordinary_walk;;
let SOURCE_NEST_HOLE_IMG_BELOW = prove
 (`!prog ctx i. i<source_ctxNumParams ctx ==> source_nestHoleImg ctx prog i=NONE`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_HOLE_IMG] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(source_ctxNumParams ctx<=i)` ASSUME_TAC THENL [ASM_MESON_TAC[NOT_LE];ASM_REWRITE_TAC[]];
    REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_NEST_HOLE_IMG] THEN
    COND_CASES_TAC THENL
     [UNDISCH_TAC `i<source_ctxNumParams ctx` THEN ASM_REWRITE_TAC[SOURCE_HI_AT;GSYM NOT_LE;LE_ADD];
      ASM_SIMP_TAC[]]]);;
let SOURCE_NO_OCCURRENCE_REPLACE = prove
 (`!e names lo hi f.
   (!i. ~(lo<=i /\ i<hi) ==> f i=NONE) /\ ~source_nestOcc names lo hi e ==>
   source_replaceFVars f e=e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_NEST_OCC;SOURCE_REPLACE_FVARS;DE_MORGAN_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_NEST_OCC_NAME_ONLY = prove
 (`!e names lo hi. source_nestOcc names 0 0 e ==> source_nestOcc names lo hi e`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[SOURCE_NEST_OCC;LT] THEN MESON_TAC[]);;
let SOURCE_ORDINARY_HOLE_RESTORATION = prove
 (`!ctx prog e.
   ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))e ==>
   source_replaceFVars(source_nestHoleImg ctx prog)e=e /\
   ~source_nestOcc(source_ctxNames ctx)0 0(source_replaceFVars(source_nestHoleImg ctx prog)e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_replaceFVars(source_nestHoleImg ctx prog)e=e` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NO_OCCURRENCE_REPLACE THEN
    MAP_EVERY EXISTS_TAC[`source_ctxNames ctx`;`source_ctxNumParams ctx`;`source_hiAt ctx(LENGTH(prog:source_nest_hole list))`] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[DE_MORGAN_THM;NOT_LE;NOT_LT] THEN
    MESON_TAC[SOURCE_NEST_HOLE_IMG_BELOW;SOURCE_NEST_HOLE_IMG_OUTSIDE];
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NEST_OCC_NAME_ONLY]]);;
let SOURCE_ORDINARY_RUN_RESTORED_NO_OCC = prove
 (`!fuel r env ctx prog dep kb e st q.
   source_nestPos r env ctx fuel prog dep kb e st=INR q /\ FST q=SourceOrdinary ==>
   ~source_nestOcc(source_ctxNames ctx)0 0(source_replaceFVars(source_nestHoleImg ctx prog)(FST(SND q)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
    `dep:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`]
    SOURCE_NEST_POS_ORDINARY_NO_OCC) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[SOURCE_ORDINARY_HOLE_RESTORATION]);;
let source_ordinary_hole_restoration_theorems=[
 "SOURCE_NEST_HOLE_IMG_BELOW",SOURCE_NEST_HOLE_IMG_BELOW;
 "SOURCE_NO_OCCURRENCE_REPLACE",SOURCE_NO_OCCURRENCE_REPLACE;
 "SOURCE_NEST_OCC_NAME_ONLY",SOURCE_NEST_OCC_NAME_ONLY;
 "SOURCE_ORDINARY_HOLE_RESTORATION",SOURCE_ORDINARY_HOLE_RESTORATION;
 "SOURCE_ORDINARY_RUN_RESTORED_NO_OCC",SOURCE_ORDINARY_RUN_RESTORED_NO_OCC];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ORDINARY HOLE RESTORATION VERIFIED] %s\n%!" name)source_ordinary_hole_restoration_theorems;;
