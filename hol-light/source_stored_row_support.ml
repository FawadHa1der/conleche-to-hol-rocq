(* Constructor support before finite assembly. The predicate is exactly
   the reached row obligation of raw joint support, retaining the actual
   stored fit, candidate tuple, group frame and occurrence map. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_family;;
open Source_stored_joint_support;;
open Source_stored_group_parameter_bound;;
open Source_parameter_bound_transport;;
let SOURCE_LFP_ROW_SUPPORT = new_definition
 `source_lfpRowSupport S D phi key grp q valid rel m j bound <=>
   !rho X idx xs. valid rho /\
    c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi(key rho))X /\
    source_lfpFit S D phi(key rho)X m idx j xs ==>
    ?b g:V->num#V list#V. c_subset(st_core S)b(bound rho X) /\
     (!z. st_mem S z b ==> source_occAdm(source_lfpGroupOccurrence D grp q)(g z) /\
      source_occHolds S(source_lfpGroupFrame S D phi key grp rho X)(g z)) /\
     (!rho' Y. rel rho rho' /\ valid rho' /\
      c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi(key rho'))Y /\
      (!z. st_mem S z b ==> source_occHolds S(source_lfpGroupFrame S D phi key grp rho' Y)(g z)) ==>
      source_lfpFit S D phi(key rho')Y m idx j xs)`;;
let SOURCE_LFP_ROW_SUPPORT_ENLARGE = prove
 (`!S D phi key grp q valid rel m j A B.
   (!rho X. c_subset(st_core S)(A rho X)(B rho X)) /\
   source_lfpRowSupport S D phi key grp q valid rel m j A ==>
   source_lfpRowSupport S D phi key grp q valid rel m j B`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_ROW_SUPPORT] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC[`rho:num->V`;`X:num->V`;`idx:V`;`xs:V list`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`rho:num->V`;`X:num->V`;`idx:V`;`xs:V list`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:V`(X_CHOOSE_THEN `g:V->num#V list#V` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC[`b:V`;`g:V->num#V list#V`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[c_subset]);;
let SOURCE_LFP_ROW_SUPPORT_ANCHOR = prove
 (`!S D phi key grp q valid rel m j np d B. np<=d /\ source_parameterBound np(d+LENGTH grp)B /\
   source_lfpRowSupport S D phi key grp q valid rel m j(\rho X. B(source_lfpGroupFrame S D phi key grp rho X)) ==>
   source_lfpRowSupport S D phi key grp q valid rel m j
    (\rho X. B(source_lfpGroupFrame S D phi key grp rho(\i. st_empty S)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_LFP_ROW_SUPPORT_ENLARGE THEN
  EXISTS_TAC `\rho X. (B:(num->V)->V)(source_lfpGroupFrame S D phi key grp rho X)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
  SUBGOAL_THEN `(B:(num->V)->V)(source_lfpGroupFrame S D phi key grp rho X)=
    B(source_lfpGroupFrame S D phi key grp rho(\i. st_empty S))` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_GROUP_PARAMETER_ANCHOR THEN MAP_EVERY EXISTS_TAC[`np:num`;`d:num`] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[c_subset]]);;
let SOURCE_LFP_ROW_SUPPORT_FROM_FRAME = prove
 (`!S D phi key grp q valid rel m j np d B. np<=d /\
   (!rho. source_smallAt S(source_lfpLevel D phi)(B rho)) /\ source_parameterBound np(d+LENGTH grp)B /\
   source_lfpRowSupport S D phi key grp q valid rel m j(\rho X. B(source_lfpGroupFrame S D phi key grp rho X)) ==>
   ?A. (!rho. source_smallAt S(source_lfpLevel D phi)(A rho)) /\ source_parameterBound np d A /\
    source_lfpRowSupport S D phi key grp q valid rel m j(\rho X. A rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `\rho. (B:(num->V)->V)(source_lfpGroupFrame S D phi key grp rho(\i. st_empty S))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_GROUP_PARAMETER_BOUND THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_LFP_ROW_SUPPORT_ANCHOR THEN MAP_EVERY EXISTS_TAC[`np:num`;`d:num`] THEN ASM_REWRITE_TAC[]]);;
let source_stored_row_support_theorems=[
 "SOURCE_LFP_ROW_SUPPORT_ENLARGE",SOURCE_LFP_ROW_SUPPORT_ENLARGE;
 "SOURCE_LFP_ROW_SUPPORT_ANCHOR",SOURCE_LFP_ROW_SUPPORT_ANCHOR;
 "SOURCE_LFP_ROW_SUPPORT_FROM_FRAME",SOURCE_LFP_ROW_SUPPORT_FROM_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED ROW SUPPORT VERIFIED] %s\n%!" name)source_stored_row_support_theorems;;
