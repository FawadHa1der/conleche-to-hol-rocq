(* Filtering preserves exactly the old-hole / tuple-coordinate support
   needed by the actual stored constructor. Removed items are recovered
   from their proved parameter-independent empty/point behavior. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_family;;
open Source_stored_group_support;;
let SOURCE_LFP_GROUP_FILTER = new_definition
 `source_lfpGroupFilter S D phi key grp rho b g=
   c_sep(st_core S)b(\j. source_lfpGroupRetain S D phi key grp rho(g j))`;;
let SOURCE_LFP_GROUP_RETAIN_TRANSFER = prove
 (`!S D phi key grp rho rho' occ.
   (!n. MEM n(MAP FST grp) ==> MEM n(source_lfpNames D)) /\
   (!m. m<source_lfpMembers D ==> source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi
      (key rho)(key rho')(source_lfpIndices D m)) /\ source_lfpGroupRetain S D phi key grp rho occ ==>
   source_lfpGroupRetain S D phi key grp rho' occ`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `FST(occ:num#V list#V)<LENGTH(grp:(kname#kexpr)list)` THENL
   [SUBGOAL_THEN `source_lfpGroupCoordinate D grp(FST(occ:num#V list#V))<source_lfpMembers D` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_LFP_GROUP_COORDINATE_BOUND THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    ASM_MESON_TAC[SOURCE_LFP_GROUP_RETAIN_EQUAL];
    REWRITE_TAC[SOURCE_LFP_GROUP_RETAIN] THEN ASM_MESON_TAC[NOT_LT]]);;
let SOURCE_LFP_GROUP_FILTER_DECODED = prove
 (`!S D phi key grp q rho X b g. SetTheory S /\ source_lfpMembers D<=source_lfpWidth D /\
   (!n. MEM n(MAP FST grp) ==> MEM n(source_lfpNames D)) /\
   c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi(key rho))X /\
   (!j. st_mem S j b ==> source_occAdm(source_lfpGroupOccurrence D grp q)(g j) /\
     source_occHolds S(source_lfpGroupFrame S D phi key grp rho X)(g j)) ==>
   c_subset(st_core S)(source_lfpGroupFilter S D phi key grp rho b g)b /\
   (!j. st_mem S j(source_lfpGroupFilter S D phi key grp rho b g) ==>
     source_lfpGroupItem S D phi key grp q rho X(g j)) /\
   (!rho' Y.
     c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi(key rho'))Y /\
     (!m. m<source_lfpMembers D ==> source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi
       (key rho)(key rho')(source_lfpIndices D m)) /\
     (!j. st_mem S j(source_lfpGroupFilter S D phi key grp rho b g) ==> source_lfpGroupItem S D phi key grp q rho' Y(g j)) ==>
     !j. st_mem S j b ==> source_occHolds S(source_lfpGroupFrame S D phi key grp rho' Y)(g j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_LFP_GROUP_FILTER] THEN ASM_SIMP_TAC[C_SEP_SUBSET;GSYM SET_THEORY];ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:V` THEN
    ASM_SIMP_TAC[SOURCE_LFP_GROUP_FILTER;st_mem;C_MEM_SEP;GSYM SET_THEORY] THEN
    REWRITE_TAC[GSYM st_mem] THEN STRIP_TAC THEN
    MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`phi:kname->num`;`key:(num->V)->num->V`;
      `grp:(kname#kexpr)list`;`q:num->num->bool`;`rho:num->V`;`X:num->V`;`(g:V->num#V list#V)j`]
      SOURCE_LFP_GROUP_SUPPORT_READING) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ASM_MESON_TAC[]];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC[`rho':num->V`;`Y:num->V`] THEN STRIP_TAC THEN X_GEN_TAC `j:V` THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_occAdm(source_lfpGroupOccurrence D grp q)((g:V->num#V list#V)j) /\
    source_occHolds S(source_lfpGroupFrame S D phi key grp rho X)(g j)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_CASES_TAC `source_lfpGroupRetain S D phi key grp rho((g:V->num#V list#V)j)` THENL
   [SUBGOAL_THEN `source_lfpGroupRetain S D phi key grp rho'((g:V->num#V list#V)j)` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_LFP_GROUP_RETAIN_TRANSFER THEN EXISTS_TAC `rho:num->V` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `source_lfpGroupItem S D phi key grp q rho' Y((g:V->num#V list#V)j)` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[SOURCE_LFP_GROUP_FILTER;st_mem;C_MEM_SEP;GSYM SET_THEORY] THEN ASM_REWRITE_TAC[GSYM st_mem];ALL_TAC] THEN
    MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`phi:kname->num`;`key:(num->V)->num->V`;
      `grp:(kname#kexpr)list`;`q:num->num->bool`;`rho':num->V`;`Y:num->V`;`(g:V->num#V list#V)j`]
      SOURCE_LFP_GROUP_SUPPORT_READING) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`phi:kname->num`;`key:(num->V)->num->V`;
      `grp:(kname#kexpr)list`;`q:num->num->bool`;`rho:num->V`;`rho':num->V`;`X:num->V`;`Y:num->V`;`(g:V->num#V list#V)j`]
      SOURCE_LFP_GROUP_SUPPORT_DISCARDED) THEN ASM_REWRITE_TAC[]]);;
let source_stored_group_filter_theorems=[
 "SOURCE_LFP_GROUP_RETAIN_TRANSFER",SOURCE_LFP_GROUP_RETAIN_TRANSFER;
 "SOURCE_LFP_GROUP_FILTER_DECODED",SOURCE_LFP_GROUP_FILTER_DECODED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED GROUP FILTER VERIFIED] %s\n%!" name)source_stored_group_filter_theorems;;
