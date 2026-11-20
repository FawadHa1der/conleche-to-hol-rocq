(* Decode supports from the actual grown source group into the outer-hole
   or indexed-tuple sum consumed by parameter-varying LFP accessibility.
   A rejected full-arity argument list is removed only after N2 proves its
   complete curried value independent of the candidate and outer frame. *)
open Con_leche;;
open Source_stored_group_slots;;
open Source_stored_hole_support;;
open Set_model_param_items;;
let SOURCE_LFP_GROUP_RETAIN = new_definition
 `source_lfpGroupRetain S D phi(key:(num->V)->num->V)grp rho(occ:num#V list#V) <=>
   LENGTH grp<=FST occ \/ source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi(key rho)
    (source_lfpIndices D(source_lfpGroupCoordinate D grp(FST occ)))(FST(SND occ))`;;
let SOURCE_LFP_GROUP_DECODE = new_definition
 `source_lfpGroupDecode S D phi grp(occ:num#V list#V)=
   if FST occ<LENGTH grp then INR(source_lfpGroupCoordinate D grp(FST occ),
    source_tupW S(source_lfpIndexLevel D phi(source_lfpGroupCoordinate D grp(FST occ)))(FST(SND occ)),SND(SND occ))
   else INL(FST occ-LENGTH grp,SND occ)`;;
let SOURCE_LFP_GROUP_HELD = new_definition
 `source_lfpGroupHeld S q rho occ <=> source_occAdm q occ /\ source_occHolds S rho occ`;;
let SOURCE_LFP_GROUP_ITEM = new_definition
 `source_lfpGroupItem S D phi key grp q rho X occ <=>
   c_parameterItem(st_core S)(source_lfpWidth D)(source_lfpIndexSpace S D phi(key rho))
    (source_lfpGroupHeld S q)(\m. m<source_lfpMembers D)rho X(source_lfpGroupDecode S D phi grp occ)`;;
let SOURCE_LFP_GROUP_SUPPORT_READING = prove
 (`!S D phi key grp q rho X occ. SetTheory S /\ source_lfpMembers D<=source_lfpWidth D /\
   (!n. MEM n(MAP FST grp) ==> MEM n(source_lfpNames D)) /\
   source_occAdm(source_lfpGroupOccurrence D grp q)occ /\ source_lfpGroupRetain S D phi key grp rho occ ==>
   (source_occHolds S(source_lfpGroupFrame S D phi key grp rho X)occ <=>
    source_lfpGroupItem S D phi key grp q rho X occ)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_LFP_GROUP_ITEM;SOURCE_LFP_GROUP_DECODE] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN `source_lfpGroupCoordinate D grp(FST(occ:num#V list#V))<source_lfpMembers D /\
     source_lfpGroupCoordinate D grp(FST occ)<source_lfpWidth D` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_LFP_GROUP_COORDINATE_BOUND;LTE_TRANS];ALL_TAC] THEN
    SUBGOAL_THEN `source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi((key:(num->V)->num->V)rho)
      (source_lfpIndices D(source_lfpGroupCoordinate D grp(FST(occ:num#V list#V))))(FST(SND occ))` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_LFP_GROUP_RETAIN;NOT_LT];ALL_TAC] THEN
    MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`phi:kname->num`;`(key:(num->V)->num->V)rho`;`X:num->V`;
      `source_lfpGroupCoordinate D grp(FST(occ:num#V list#V))`;`FST(SND(occ:num#V list#V))`;`SND(SND(occ:num#V list#V))`]
      SOURCE_LFP_HOLE_FITTING) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[C_PARAMETER_ITEM_RIGHT;SOURCE_OCC_HOLDS;SOURCE_LFP_GROUP_FRAME_FRESH;FST;SND];
    SUBGOAL_THEN `LENGTH(grp:(kname#kexpr)list)<=FST(occ:num#V list#V)` ASSUME_TAC THENL
     [ASM_MESON_TAC[NOT_LT];ALL_TAC] THEN
    SUBGOAL_THEN `(q:num->num->bool)(FST(occ:num#V list#V)-LENGTH(grp:(kname#kexpr)list))(LENGTH(FST(SND occ)))` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_LFP_GROUP_OCCURRENCE_OUTER THEN EXISTS_TAC `D:source_lfp_datum` THEN
      ASM_MESON_TAC[SOURCE_OCC_ADM];ALL_TAC] THEN
    ASM_SIMP_TAC[C_PARAMETER_ITEM_LEFT;SOURCE_LFP_GROUP_HELD;SOURCE_OCC_ADM;SOURCE_OCC_HOLDS;
      SOURCE_LFP_GROUP_FRAME_OUTER;FST;SND]]);;
let SOURCE_LFP_GROUP_RETAIN_EQUAL = prove
 (`!S D phi key grp rho rho' occ.
   source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi
    (key rho)(key rho')(source_lfpIndices D(source_lfpGroupCoordinate D grp(FST occ))) ==>
   (source_lfpGroupRetain S D phi key grp rho occ <=> source_lfpGroupRetain S D phi key grp rho' occ)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_GROUP_RETAIN] THEN
  MESON_TAC[SOURCE_TELE_EQ_SPINE]);;
let SOURCE_LFP_GROUP_SUPPORT_DISCARDED = prove
 (`!S D phi key grp q rho rho' X Y occ. SetTheory S /\ source_lfpMembers D<=source_lfpWidth D /\
   (!n. MEM n(MAP FST grp) ==> MEM n(source_lfpNames D)) /\
   c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi(key rho))X /\
   c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi(key rho'))Y /\
   (!m. m<source_lfpMembers D ==> source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi
      (key rho)(key rho')(source_lfpIndices D m)) /\
   source_occAdm(source_lfpGroupOccurrence D grp q)occ /\ ~source_lfpGroupRetain S D phi key grp rho occ ==>
   (source_occHolds S(source_lfpGroupFrame S D phi key grp rho X)occ <=>
    source_occHolds S(source_lfpGroupFrame S D phi key grp rho' Y)occ)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FST(occ:num#V list#V)<LENGTH grp /\
    ~source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi((key:(num->V)->num->V)rho)
      (source_lfpIndices D(source_lfpGroupCoordinate D grp(FST occ)))(FST(SND occ))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_GROUP_RETAIN;NOT_LE];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpGroupCoordinate D grp(FST(occ:num#V list#V))<source_lfpMembers D /\
    source_lfpGroupCoordinate D grp(FST occ)<source_lfpWidth D` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_GROUP_COORDINATE_BOUND;LTE_TRANS];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(FST(SND(occ:num#V list#V)))=
    LENGTH(source_lfpIndices D(source_lfpGroupCoordinate D grp(FST occ)))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_GROUP_OCCURRENCE_FRESH THEN EXISTS_TAC `q:num->num->bool` THEN
    ASM_MESON_TAC[SOURCE_OCC_ADM];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_OCC_HOLDS] THEN ASM_SIMP_TAC[SOURCE_LFP_GROUP_FRAME_FRESH] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC SOURCE_LFP_HOLE_INVALID THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_stored_group_support_theorems=[
 "SOURCE_LFP_GROUP_SUPPORT_READING",SOURCE_LFP_GROUP_SUPPORT_READING;
 "SOURCE_LFP_GROUP_RETAIN_EQUAL",SOURCE_LFP_GROUP_RETAIN_EQUAL;
 "SOURCE_LFP_GROUP_SUPPORT_DISCARDED",SOURCE_LFP_GROUP_SUPPORT_DISCARDED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED GROUP SUPPORT VERIFIED] %s\n%!" name)source_stored_group_support_theorems;;
