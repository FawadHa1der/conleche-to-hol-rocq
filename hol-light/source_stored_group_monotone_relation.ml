(* Mutual-container frames compare ordered candidate tuples, while their
   enclosing hole assignments follow the directed occurrence relation. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_family;;
open Set_theory_tuple;;
open Source_occurrence_monotone;;
open Source_stored_group_relation;;
open Source_stored_group_index_values;;
open Source_stored_frame_hole_mono;;
let SOURCE_LFP_GROUP_MONO_REL = new_definition
 `source_lfpGroupMonoRel S D psi grp key rel sigma sigma' <=>
   ?rho rho' X Y. rel rho rho' /\
    c_inTupleSpace(st_core S)(source_lfpLevel D psi)(source_lfpWidth D)(source_lfpIndexSpace S D psi(key rho))X /\
    c_inTupleSpace(st_core S)(source_lfpLevel D psi)(source_lfpWidth D)(source_lfpIndexSpace S D psi(key rho'))Y /\
    c_tupleLe(st_core S)(source_lfpWidth D)(source_lfpIndexSpace S D psi(key rho))X Y /\
    sigma=source_consValues(source_lfpGroupValues S D psi(key rho)X grp)rho /\
    sigma'=source_consValues(source_lfpGroupValues S D psi(key rho')Y grp)rho'`;;
let SOURCE_LFP_GROUP_MONO_REL_FORGET = prove
 (`!S D psi grp key rel sigma sigma'.
   source_lfpGroupMonoRel S D psi grp key rel sigma sigma' ==>
   source_lfpGroupRel S D psi grp key rel sigma sigma'`,
  REWRITE_TAC[SOURCE_LFP_GROUP_MONO_REL;SOURCE_LFP_GROUP_REL] THEN MESON_TAC[]);;
let SOURCE_LFP_GROUP_MONO_AGREE = prove
 (`!S D psi grp key rel mask. source_agreesOff rel mask ==>
   source_agreesOff(source_lfpGroupMonoRel S D psi grp key rel)(source_groupMask(LENGTH grp)mask)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`psi:kname->num`;`grp:(kname#kexpr)list`;
   `key:(num->V)->num->V`;`rel:(num->V)->(num->V)->bool`;`mask:num->bool`]SOURCE_LFP_GROUP_REL_AGREE) THEN
  ASM_REWRITE_TAC[SOURCE_AGREES_OFF] THEN MESON_TAC[SOURCE_LFP_GROUP_MONO_REL_FORGET]);;
let SOURCE_LFP_GROUP_MONO_SAME = prove
 (`!S D psi grp key rel rho rho' X.
   rel rho rho' /\
   (!m. m<source_lfpWidth D ==> source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)psi(key rho)(key rho')(source_lfpIndices D m)) /\
   c_inTupleSpace(st_core S)(source_lfpLevel D psi)(source_lfpWidth D)(source_lfpIndexSpace S D psi(key rho))X ==>
   source_lfpGroupMonoRel S D psi grp key rel
    (source_consValues(source_lfpGroupValues S D psi(key rho)X grp)rho)
    (source_consValues(source_lfpGroupValues S D psi(key rho')X grp)rho')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_LFP_GROUP_MONO_REL] THEN
  MAP_EVERY EXISTS_TAC[`rho:num->V`;`rho':num->V`;`X:num->V`;`X:num->V`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_INDEX_TUPLE_AGREEMENT];
    REWRITE_TAC[c_tupleLe;c_famLe;c_subset]]);;
let SOURCE_LFP_GROUP_MONO_OCC = prove
 (`!S D psi grp key rel q. SetTheory S /\
   source_lfpWidth D=source_lfpMembers D /\
   (!name. MEM name(MAP FST grp) ==> MEM name(source_lfpNames D)) /\
   (!rho rho'. rel rho rho' ==> !m. m<source_lfpWidth D ==>
    source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)psi(key rho)(key rho')(source_lfpIndices D m)) /\
   source_occMono S q rel ==>
   source_occMono S(source_lfpGroupOccurrence D grp q)(source_lfpGroupMonoRel S D psi grp key rel)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_OCC_MONO] THEN
  MAP_EVERY X_GEN_TAC[`i:num`;`n:num`] THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_HOLE_ON;SOURCE_LFP_GROUP_MONO_REL] THEN
  MAP_EVERY X_GEN_TAC[`sigma:num->V`;`sigma':num->V`] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:num->V`(X_CHOOSE_THEN `rho':num->V`
    (X_CHOOSE_THEN `X:num->V`(X_CHOOSE_THEN `Y:num->V` STRIP_ASSUME_TAC)))) THEN
  X_GEN_TAC `vs:V list` THEN DISCH_TAC THEN
  UNDISCH_TAC `source_lfpGroupOccurrence D grp q i n` THEN REWRITE_TAC[SOURCE_LFP_GROUP_OCCURRENCE] THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `p:kname#kexpr` STRIP_ASSUME_TAC)) STRIP_ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[SOURCE_LFP_GROUP_VALUE_AT] THEN
    MATCH_MP_TAC SOURCE_LFP_FRAME_HOLE_MONO THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `MEM(FST(p:kname#kexpr))(MAP FST(grp:(kname#kexpr)list))` ASSUME_TAC THENL
       [REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `p:kname#kexpr` THEN ASM_REWRITE_TAC[] THEN
        ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];
        ASM_MESON_TAC[SOURCE_LFP_MEMBER_SELECTED]];
      ASM_MESON_TAC[]];
    ASM_SIMP_TAC[SOURCE_LFP_GROUP_VALUES_OUTER] THEN
    UNDISCH_TAC `source_occMono S q rel` THEN REWRITE_TAC[SOURCE_OCC_MONO;SOURCE_HOLE_ON] THEN
    ASM_MESON_TAC[]]);;
let source_stored_group_monotone_relation_theorems=[
 "SOURCE_LFP_GROUP_MONO_REL_FORGET",SOURCE_LFP_GROUP_MONO_REL_FORGET;
 "SOURCE_LFP_GROUP_MONO_AGREE",SOURCE_LFP_GROUP_MONO_AGREE;
 "SOURCE_LFP_GROUP_MONO_SAME",SOURCE_LFP_GROUP_MONO_SAME;
 "SOURCE_LFP_GROUP_MONO_OCC",SOURCE_LFP_GROUP_MONO_OCC];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED GROUP MONOTONE RELATION VERIFIED] %s\n%!" name)source_stored_group_monotone_relation_theorems;;
