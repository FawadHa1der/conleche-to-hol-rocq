(* Actual field and recursive-argument prefixes preserve the inherited
   hole slots; current group slots retain the constructed own candidate law. *)
open Con_leche;;
open Source_candidate_hole_admissible;;
open Source_stored_group_values;;
open Source_hole_telescope;;
open Source_member_holes;;
open Source_ctor_return;;
let SOURCE_HOLE_PREFIX_VALUE = prove
 (`!xs d i rho. i<d ==>
   source_consValues xs rho((d+LENGTH xs)-1-i)=rho(d-1-i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[SOURCE_OFFSET_ADD] THEN ONCE_REWRITE_TAC[ADD_SYM] THEN
  REWRITE_TAC[SOURCE_CONS_VALUES_OUTER]);;
let SOURCE_CLOSED_HOLES_PREFIX_AGREE = prove
 (`!xs d lo hi rho candidate. hi<=d /\ source_agreeOff(source_closedHoles d lo hi)rho candidate ==>
   source_agreeOff(source_closedHoles(d+LENGTH xs)lo hi)(source_consValues xs rho)(source_consValues xs candidate)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CONS_VALUES;LENGTH;ADD_CLAUSES];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_CONS_VALUES;LENGTH;ADD_CLAUSES] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`SUC d`;`lo:num`;`hi:num`;`vpush(h:V)rho`;`vpush(h:V)candidate`]) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[LE];ASM_SIMP_TAC[SOURCE_CLOSED_HOLES_SHIFT;SOURCE_AGREE_OFF_PUSH]]);;
let SOURCE_ADMISSIBLE_HOLE_PREFIX = prove
 (`!S D phi params b m G rho d i xs. i<d /\ source_lfpHoleAdmissible S D phi params b m G(rho(d-1-i)) ==>
   source_lfpHoleAdmissible S D phi params b m G(source_consValues xs rho((d+LENGTH xs)-1-i))`,
  SIMP_TAC[SOURCE_HOLE_PREFIX_VALUE]);;
let SOURCE_CANDIDATE_GROUP_PREFIX_ADMISSIBLE = prove
 (`!S D phi params target X b G grp rho j p hi xs.
   SetTheory S /\ source_nthOption grp j=SOME p /\
   source_lfpMember D(FST p)<source_lfpWidth D /\
   c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi params)X /\
   source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi params target(source_lfpIndices D(source_lfpMember D(FST p))) ==>
   source_lfpHoleAdmissible S D phi target b(source_lfpMember D(FST p))
    (c_nestAddOwn(st_core S)G b(source_lfpWidth D)(source_lfpIndexSpace S D phi target)X)
    (source_consValues xs(source_consValues(source_lfpGroupValues S D phi params X grp)rho)
      ((hi+LENGTH grp+LENGTH xs)-1-(hi+j)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `j<LENGTH(grp:(kname#kexpr)list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `hi+j<hi+LENGTH(grp:(kname#kexpr)list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;LT_ADD_LCANCEL];ALL_TAC] THEN
  SUBGOAL_THEN `source_consValues xs(source_consValues(source_lfpGroupValues S D phi params X grp)rho)
    ((hi+LENGTH grp+LENGTH xs)-1-(hi+j))=source_lfpHole S D phi params X(source_lfpMember D(FST(p:kname#kexpr)))` SUBST1_TAC THENL
   [ASM_SIMP_TAC[SOURCE_HOLE_PREFIX_VALUE;SOURCE_BLOCK_HOLE_INDEX] THEN
    MATCH_MP_TAC SOURCE_LFP_GROUP_VALUE_AT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_LFP_CANDIDATE_HOLE_ADMISSIBLE THEN ASM_REWRITE_TAC[]]);;
let source_candidate_hole_prefix_theorems=[
 "SOURCE_HOLE_PREFIX_VALUE",SOURCE_HOLE_PREFIX_VALUE;
 "SOURCE_CLOSED_HOLES_PREFIX_AGREE",SOURCE_CLOSED_HOLES_PREFIX_AGREE;
 "SOURCE_ADMISSIBLE_HOLE_PREFIX",SOURCE_ADMISSIBLE_HOLE_PREFIX;
 "SOURCE_CANDIDATE_GROUP_PREFIX_ADMISSIBLE",SOURCE_CANDIDATE_GROUP_PREFIX_ADMISSIBLE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CANDIDATE HOLE PREFIX VERIFIED] %s\n%!" name)source_candidate_hole_prefix_theorems;;
