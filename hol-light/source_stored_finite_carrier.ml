(* Finite constructor collection yields a universally small, finite
   parameter-invariant accessibility bound for the actual stored carrier.
   The supplied per-row proofs are consumed through raw joint support. *)
open Con_leche;;
open Set_theory_core;;
open Set_model_access;;
open Source_recursive_fields;;
open Source_parameter_bound_transport;;
open Source_stored_frame_support_collect;;
open Source_stored_joint_carrier;;
let SOURCE_LFP_FINITE_CARRIER_ACCESS = prove
 (`!S D phi key grp q valid rel np d. SetTheory S /\ source_lfpCore S D /\
   source_lfpMembers D<=source_lfpWidth D /\
   (!n. MEM n(MAP FST grp) ==> MEM n(source_lfpNames D)) /\
   (!rho rho' m. rel rho rho' /\ m<source_lfpMembers D ==>
    source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi(key rho)(key rho')(source_lfpIndices D m)) /\
   (!rho. valid rho ==> source_lfpParamSat S D phi(key rho)) /\
   (!m j. m<source_lfpMembers D /\ j<LENGTH(source_lfpFields D m) ==>
    ?A. (!rho. source_smallAt S(source_lfpLevel D phi)(A rho)) /\ source_parameterBound np d A /\
     source_lfpRowSupport S D phi key grp q valid rel m j(\rho X. A rho)) ==>
   ?A. (!rho. source_smallAt S(source_lfpLevel D phi)(A rho)) /\ source_parameterBound np d A /\
    (!rho m idx x. valid rho /\ m<source_lfpMembers D /\ st_mem S idx(source_lfpIndexSpace S D phi(key rho)m) /\
     st_mem S x(st_app S(source_lfpCarrier S D phi(key rho)m)idx) ==>
     ?b g:V->num#V list#V. c_subset(st_core S)b(A rho) /\
      (!z. st_mem S z b ==> source_occAdm q(g z) /\ source_occHolds S rho(g z)) /\
      (!rho'. rel rho rho' /\ valid rho' /\ (!z. st_mem S z b ==> source_occHolds S rho'(g z)) ==>
       st_mem S x(st_app S(source_lfpCarrier S D phi(key rho')m)idx)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`phi:kname->num`;`key:(num->V)->num->V`;
   `grp:(kname#kexpr)list`;`q:num->num->bool`;`valid:(num->V)->bool`;`rel:(num->V)->(num->V)->bool`;`np:num`;`d:num`]
   SOURCE_LFP_FINITE_SUPPORT_COLLECT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:(num->V)->V` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\rho:num->V. c_accPaths(st_core S)(B rho)` THEN REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_SMALL_AT;st_mem;st_tg] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC C_ACCPATHS_MEM THEN ASM_REWRITE_TAC[GSYM SET_THEORY] THEN
    ASM_MESON_TAC[SOURCE_SMALL_AT;st_mem;st_tg];
    UNDISCH_TAC `source_parameterBound np d(B:(num->V)->V)` THEN
    REWRITE_TAC[SOURCE_PARAMETER_BOUND] THEN MESON_TAC[];
    MATCH_MP_TAC SOURCE_LFP_JOINT_CARRIER_ACCESS THEN EXISTS_TAC `grp:(kname#kexpr)list` THEN ASM_REWRITE_TAC[]]);;
let source_stored_finite_carrier_theorems=[
 "SOURCE_LFP_FINITE_CARRIER_ACCESS",SOURCE_LFP_FINITE_CARRIER_ACCESS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED FINITE CARRIER VERIFIED] %s\n%!" name)source_stored_finite_carrier_theorems;;
