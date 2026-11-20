(* The finite support bound ranges over exactly the stored members and
   their actual constructor rows. Fitted rows supply their own valid
   position, so unsupported out-of-range choices are never used. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_family;;
open Source_stored_lfp_data;;
open Source_ctor_access;;
open Source_block_telescope;;
open Source_stored_row_support;;
open Source_stored_joint_support;;
open Source_finite_parameter_bounds;;
open Source_recursive_finite_bounds;;
open Source_parameter_bound_transport;;
let SOURCE_LFP_FINITE_SUPPORT_BOUND = new_definition
 `source_lfpFiniteSupportBound S D (B:num->num->(num->V)->V) rho=
   source_finiteBound S(source_lfpMembers D)(\m.
    source_finiteBound S(LENGTH(source_lfpFields D m))(\j. B m j rho))`;;
let SOURCE_LFP_FINITE_SUPPORT_SMALL = prove
 (`!S D phi B. SetTheory S /\
   (!m j rho. m<source_lfpMembers D /\ j<LENGTH(source_lfpFields D m) ==>
    source_smallAt S(source_lfpLevel D phi)(B m j rho)) ==>
   !rho. source_smallAt S(source_lfpLevel D phi)(source_lfpFiniteSupportBound S D B rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_FINITE_SUPPORT_BOUND] THEN
  MATCH_MP_TAC SOURCE_FINITE_BOUND_SMALL THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SOURCE_FINITE_BOUND_SMALL THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_LFP_FINITE_SUPPORT_PARAMETER_BOUND = prove
 (`!S D np d B. (!m j. m<source_lfpMembers D /\ j<LENGTH(source_lfpFields D m) ==>
   source_parameterBound np d(B m j)) ==>
   source_parameterBound np d(source_lfpFiniteSupportBound S D B)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PARAMETER_BOUND;SOURCE_LFP_FINITE_SUPPORT_BOUND] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC[`rho:num->V`;`rho':num->V`] THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_FINITE_BOUND_CONG THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_FINITE_BOUND_CONG THEN ASM_MESON_TAC[]);;
let SOURCE_LFP_FINITE_SUPPORT_CONTAINS = prove
 (`!S D B rho m j. SetTheory S /\ m<source_lfpMembers D /\ j<LENGTH(source_lfpFields D m) ==>
   c_subset(st_core S)(B m j rho)(source_lfpFiniteSupportBound S D B rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_LFP_FINITE_SUPPORT_BOUND;c_subset;GSYM st_mem] THEN
  X_GEN_TAC `z:V` THEN DISCH_TAC THEN ASM_SIMP_TAC[SOURCE_FINITE_BOUND_MEM] THEN
  EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[SOURCE_FINITE_BOUND_MEM] THEN
  EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[]);;
let SOURCE_LFP_FINITE_SUPPORT_RAW = prove
 (`!S D phi key grp q valid rel B. SetTheory S /\
   (!m j. m<source_lfpMembers D /\ j<LENGTH(source_lfpFields D m) ==>
    source_lfpRowSupport S D phi key grp q valid rel m j(\rho X. B m j rho)) ==>
   source_lfpRawJointSupport S D phi key grp q valid rel(source_lfpFiniteSupportBound S D B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_LFP_RAW_JOINT_SUPPORT] THEN
  MAP_EVERY X_GEN_TAC[`rho:num->V`;`X:num->V`;`m:num`;`idx:V`;`j:num`;`xs:V list`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `j<LENGTH(source_lfpFields D m)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FIT;SOURCE_CTOR_FITS_AT;SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpRowSupport S D phi key grp q valid rel m j(\rho X. B m j rho)` MP_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_LFP_ROW_SUPPORT] THEN
  DISCH_THEN(MP_TAC o SPECL[`rho:num->V`;`X:num->V`;`idx:V`;`xs:V list`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:V`(X_CHOOSE_THEN `g:V->num#V list#V` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC[`b:V`;`g:V->num#V list#V`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `c_subset(st_core S)(B m j rho)(source_lfpFiniteSupportBound S D B rho)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_FINITE_SUPPORT_CONTAINS THEN ASM_REWRITE_TAC[];ASM_MESON_TAC[c_subset]]);;
let source_stored_finite_support_theorems=[
 "SOURCE_LFP_FINITE_SUPPORT_SMALL",SOURCE_LFP_FINITE_SUPPORT_SMALL;
 "SOURCE_LFP_FINITE_SUPPORT_PARAMETER_BOUND",SOURCE_LFP_FINITE_SUPPORT_PARAMETER_BOUND;
 "SOURCE_LFP_FINITE_SUPPORT_CONTAINS",SOURCE_LFP_FINITE_SUPPORT_CONTAINS;
 "SOURCE_LFP_FINITE_SUPPORT_RAW",SOURCE_LFP_FINITE_SUPPORT_RAW];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED FINITE SUPPORT VERIFIED] %s\n%!" name)source_stored_finite_support_theorems;;
