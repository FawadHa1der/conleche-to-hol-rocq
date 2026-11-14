(* N2's progressive equality preserves tuple membership and the complete
   curried hole values, including their off-domain behavior. *)
open Con_leche;;
open Set_theory_tuple;;
open Source_stored_group_index_agreement;;
open Source_stored_group_values;;
let SOURCE_LFP_INDEX_TUPLE_AGREEMENT = prove
 (`!S D phi rho rho'.
   (!m. m<source_lfpWidth D ==> source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi rho rho'(source_lfpIndices D m)) ==>
   !X. c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi rho)X <=>
    c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi rho')X`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!m. m<source_lfpWidth D ==> source_lfpIndexSpace S D phi rho m=source_lfpIndexSpace S D phi rho' m`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_LFP_INDEX_SPACE_AGREEMENT];REWRITE_TAC[c_inTupleSpace] THEN ASM_MESON_TAC[]]);;
let SOURCE_LFP_HOLE_AGREEMENT = prove
 (`!S D phi rho rho' X m.
   source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi rho rho'(source_lfpIndices D m) ==>
   source_lfpHole S D phi rho X m=source_lfpHole S D phi rho' X m`,
  REWRITE_TAC[SOURCE_LFP_HOLE] THEN MESON_TAC[SOURCE_TELE_EQ_HOLE]);;
let SOURCE_LFP_GROUP_VALUES_AGREEMENT = prove
 (`!S D phi rho rho' X grp.
   (!p. MEM p grp ==> source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi rho rho'
     (source_lfpIndices D(source_lfpMember D(FST(p:kname#kexpr))))) ==>
   source_lfpGroupValues S D phi rho X grp=source_lfpGroupValues S D phi rho' X grp`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_LFP_GROUP_VALUES] THEN
  MATCH_MP_TAC MAP_EQ THEN BETA_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `p:kname#kexpr` THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_LFP_HOLE_AGREEMENT THEN ASM_MESON_TAC[]);;
let SOURCE_LFP_GROUP_REL_SAME_TUPLE = prove
 (`!S D phi grp key rel rho rho' X. rel rho rho' /\
   (!m. m<source_lfpWidth D ==> source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi(key rho)(key rho')(source_lfpIndices D m)) /\
   c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi(key rho))X ==>
   source_lfpGroupRel S D phi grp key rel
    (source_consValues(source_lfpGroupValues S D phi(key rho)X grp)rho)
    (source_consValues(source_lfpGroupValues S D phi(key rho')X grp)rho')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_LFP_GROUP_REL] THEN
  MAP_EVERY EXISTS_TAC[`rho:num->V`;`rho':num->V`;`X:num->V`;`X:num->V`] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_LFP_INDEX_TUPLE_AGREEMENT]);;
let source_stored_group_index_values_theorems=[
 "SOURCE_LFP_INDEX_TUPLE_AGREEMENT",SOURCE_LFP_INDEX_TUPLE_AGREEMENT;
 "SOURCE_LFP_HOLE_AGREEMENT",SOURCE_LFP_HOLE_AGREEMENT;
 "SOURCE_LFP_GROUP_VALUES_AGREEMENT",SOURCE_LFP_GROUP_VALUES_AGREEMENT;
 "SOURCE_LFP_GROUP_REL_SAME_TUPLE",SOURCE_LFP_GROUP_REL_SAME_TUPLE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED GROUP INDEX VALUES VERIFIED] %s\n%!" name)source_stored_group_index_values_theorems;;
