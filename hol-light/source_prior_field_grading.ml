(* Preserve row positions while extracting the graded original field
   telescope from the checked record's prior-environment reading. *)
open Con_leche;;
open Source_accepted_prior_readings;;
open Source_recorded_operator_bounds;;
let SOURCE_PRIOR_ROWS_GOOD = prove
 (`!S cval env next out phi rho hi css outs.
   ALL2(ALL2(source_priorCtorFields S cval env next out phi rho hi))css outs ==>
   ALL2(ALL2(\c q. source_goodFields S cval env phi rho(source_readCtorFields hi(SND c)(SND q))))css outs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_ALL2_MONO THEN
  EXISTS_TAC `ALL2(source_priorCtorFields S cval env next out phi rho hi)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_ALL2_MONO THEN
  EXISTS_TAC `source_priorCtorFields S cval env next out phi rho hi` THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[SOURCE_PRIOR_CTOR_FIELDS] THEN MESON_TAC[]);;
let SOURCE_RECORDED_PRIOR_GOOD = prove
 (`!S cval env next out phi rho ctx p outs m j fs.
   source_ctxNames ctx=source_memberNames p /\ m<LENGTH(source_ctxNames ctx) /\
   ALL2(ALL2(source_priorCtorFields S cval env next out phi rho(source_hiAt ctx 0)))
      (MAP source_ms_ctors(source_bs_members p))outs /\
   source_nthOption(source_recordedFields ctx p outs m)j=SOME fs ==>
   source_goodFields S cval env phi rho fs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_RECORDED_FIELD_AT THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`p:source_block_shape`;`outs:((source_nest_kind list#kexpr)list)list`;`m:num`;`j:num`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_PRIOR_ROWS_GOOD THEN
  MAP_EVERY EXISTS_TAC[`next:kname->(kname->num)->V`;`out:kenv`] THEN ASM_REWRITE_TAC[]);;
let source_prior_field_grading_theorems=[
 "SOURCE_PRIOR_ROWS_GOOD",SOURCE_PRIOR_ROWS_GOOD;
 "SOURCE_RECORDED_PRIOR_GOOD",SOURCE_RECORDED_PRIOR_GOOD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PRIOR FIELD GRADING VERIFIED] %s\n%!" name)source_prior_field_grading_theorems;;
