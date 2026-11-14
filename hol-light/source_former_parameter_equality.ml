(* The accepted parameter telescope is graded, so the source's weak
   parameter comparisons identify actual argument lists, including proofs. *)
open Con_leche;;
open Source_spine_weak_equal;;
let SOURCE_STORED_FORMER_PARAMETERS_GOOD = prove
 (`!S cval env phi r np ms cv s rho. SetTheory S /\ source_callsSound S cval env phi r /\
   source_checkBlockTele r env np ms=INR(cv,s) ==>
   source_goodFields S cval env phi rho(source_formerParameters np cv)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_GRADED_TELESCOPE_FIELDS THEN
  EXISTS_TAC `source_mkPis(source_formerIndices np cv)(ESort s)` THEN
  SUBGOAL_THEN `source_mkPis(source_formerParameters np cv)(source_mkPis(source_formerIndices np cv)(ESort s))=cv_type cv`
   SUBST1_TAC THENL [ASM_MESON_TAC[SOURCE_STORED_FORMER_TELESCOPE];ASM_MESON_TAC[SOURCE_BLOCK_FORMER_TYPE;SOURCE_GRADEDTY]]);;
let SOURCE_ACCEPTED_FORMER_PARAMETERS_GOOD = prove
 (`!S cval env phi r p isRec out cvs p1 cv rho. SetTheory S /\ source_callsSound S cval env phi r /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ MEM cv cvs ==>
   source_goodFields S cval env phi rho(source_formerParameters(source_bs_nP p)cv)`,
  MESON_TAC[SOURCE_BLOCK_INDS_MEMBER;SOURCE_STORED_FORMER_PARAMETERS_GOOD]);;
let SOURCE_ACCEPTED_PARAMETER_WEAK_EQUAL = prove
 (`!S cval env phi r p isRec out cvs p1 first cv rho xs ys.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nthOption cvs 0=SOME first /\ MEM cv cvs /\
   source_spineFit S cval env phi rho(source_formerParameters(source_bs_nP p)first)xs /\
   source_spineFit S cval env phi rho(source_formerParameters(source_bs_nP p)cv)ys /\
   ALL2(source_weakEq S)xs ys ==> xs=ys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM(first:constant_val)cvs` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S cval env phi rho(source_formerParameters(source_bs_nP p)first)ys` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_STORED_PARAMETER_FIT];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_GOOD_SPINE_WEAK_EQUAL THEN
  MAP_EVERY EXISTS_TAC[`source_formerParameters(source_bs_nP p)first`;`S:st_ops`;`cval:kname->(kname->num)->V`;
    `env:kenv`;`phi:kname->num`;`rho:num->V`] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_ACCEPTED_FORMER_PARAMETERS_GOOD]);;
let source_former_parameter_equality_theorems=[
 "SOURCE_STORED_FORMER_PARAMETERS_GOOD",SOURCE_STORED_FORMER_PARAMETERS_GOOD;
 "SOURCE_ACCEPTED_FORMER_PARAMETERS_GOOD",SOURCE_ACCEPTED_FORMER_PARAMETERS_GOOD;
 "SOURCE_ACCEPTED_PARAMETER_WEAK_EQUAL",SOURCE_ACCEPTED_PARAMETER_WEAK_EQUAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FORMER PARAMETER EQUALITY VERIFIED] %s\n%!" name)source_former_parameter_equality_theorems;;
