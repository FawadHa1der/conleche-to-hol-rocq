(* Actual group values occupy exactly the fresh hole prefix. Agreement
   outside the old closed-hole mask therefore gives agreement outside the
   extended mask, independently of candidate values and key parameters. *)
open Con_leche;;
open Source_hole_assignments;;
open Source_hole_frames;;
open Source_stored_group_slots;;
open Source_stored_group_relation;;
let SOURCE_LFP_GROUP_CLOSED_AGREE = prove
 (`!S D phi key grp np hi rho rho' X Y. np<=hi /\
   source_agreeOff(source_closedHoles hi np hi)rho rho' ==>
   source_agreeOff(source_closedHoles(hi+LENGTH grp)np(hi+LENGTH grp))
    (source_lfpGroupFrame S D phi key grp rho X)(source_lfpGroupFrame S D phi key grp rho' Y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC `np<=hi` THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC o REWRITE_RULE[LE_EXISTS]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CLOSED_HOLES_PREFIX]) THEN
  REWRITE_TAC[GSYM ADD_ASSOC;SOURCE_CLOSED_HOLES_PREFIX;SOURCE_LFP_GROUP_FRAME] THEN
  MP_TAC(SPECL[`source_lfpGroupValues S D phi(key(rho:num->V))X grp`;
   `source_lfpGroupValues S D phi(key(rho':num->V))Y grp`;`k:num`;`rho:num->V`;`rho':num->V`]
   SOURCE_CONS_VALUES_PREFIX) THEN
  ASM_REWRITE_TAC[SOURCE_LFP_GROUP_VALUES_LENGTH]);;
let SOURCE_LFP_GROUP_CLOSED_REL = prove
 (`!S D phi key grp np hi rel. np<=hi /\ source_agreesOff rel(source_closedHoles hi np hi) ==>
   source_agreesOff(source_lfpGroupRel S D phi grp key rel)(source_closedHoles(hi+LENGTH grp)np(hi+LENGTH grp))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_AGREES_OFF] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC[`sigma:num->V`;`sigma':num->V`] THEN REWRITE_TAC[SOURCE_LFP_GROUP_REL] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:num->V`(X_CHOOSE_THEN `rho':num->V`
   (X_CHOOSE_THEN `X:num->V`(X_CHOOSE_THEN `Y:num->V` STRIP_ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[GSYM SOURCE_LFP_GROUP_FRAME] THEN
  MATCH_MP_TAC SOURCE_LFP_GROUP_CLOSED_AGREE THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_stored_group_closed_agreement_theorems=[
 "SOURCE_LFP_GROUP_CLOSED_AGREE",SOURCE_LFP_GROUP_CLOSED_AGREE;
 "SOURCE_LFP_GROUP_CLOSED_REL",SOURCE_LFP_GROUP_CLOSED_REL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED GROUP CLOSED AGREEMENT VERIFIED] %s\n%!" name)source_stored_group_closed_agreement_theorems;;
