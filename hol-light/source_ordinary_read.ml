(* The actual positivity result supplies hole independence of its closed
   reading. Source free/bound-variable bounds remain explicit. *)
open Con_leche;;
open Source_syntax;;
open Source_nest_records;;
open Source_nest_syntax;;
open Source_nest_walk;;
open Source_hole_frames;;
open Source_hole_closing;;
open Source_ordinary_walk;;
let SOURCE_ORDINARY_READ_NO_HOLES = prove
 (`!fuel r env ctx prog dep kb e st ty st'.
   source_nestPos r env ctx fuel prog dep kb e st=INR(SourceOrdinary,(ty,st')) /\
   source_fvarRange ty<=dep /\ source_bvarBound ty=0 ==>
   source_noHoles(source_closedHoles dep(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog)))(source_readAt dep ty)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_READ_NO_HOLES THEN
  EXISTS_TAC `source_ctxNames ctx` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
    `dep:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`(SourceOrdinary,(ty:kexpr,st':source_nest_state))`]
    SOURCE_NEST_POS_ORDINARY_NO_OCC) THEN ASM_REWRITE_TAC[FST;SND]);;
let SOURCE_ORDINARY_READ_INDEPENDENT = prove
 (`!fuel r env ctx prog dep kb e st ty st' S cval phi rho rho'.
   source_nestPos r env ctx fuel prog dep kb e st=INR(SourceOrdinary,(ty,st')) /\
   source_fvarRange ty<=dep /\ source_bvarBound ty=0 /\
   source_agreeOff(source_closedHoles dep(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog)))rho rho' ==>
   interp S cval env(source_readAt dep ty)phi rho=interp S cval env(source_readAt dep ty)phi rho'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
    `dep:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`ty:kexpr`;`st':source_nest_state`]
    SOURCE_ORDINARY_READ_NO_HOLES) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_NO_HOLES_READING THEN
  EXISTS_TAC `source_closedHoles dep(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))` THEN
  ASM_REWRITE_TAC[]);;
let source_ordinary_read_theorems = [
 "SOURCE_ORDINARY_READ_NO_HOLES",SOURCE_ORDINARY_READ_NO_HOLES;
 "SOURCE_ORDINARY_READ_INDEPENDENT",SOURCE_ORDINARY_READ_INDEPENDENT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ORDINARY READ VERIFIED] %s\n%!" name)source_ordinary_read_theorems;;
