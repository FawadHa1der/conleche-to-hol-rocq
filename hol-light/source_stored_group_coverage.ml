(* Every component of the selected stored block occurs in the executed
   whole mutual group.  Name uniqueness is the constructed table-shape
   law, so no component is lost by the semantic member selector. *)
open Con_leche;;
open Source_ctor_position_metadata;;
open Source_stored_lfp_shape;;
open Source_stored_group_selection;;
let SOURCE_LFP_MEMBER_AT = prove
 (`!D n m. source_lfpTableShape D /\ source_nthOption(source_lfpNames D)m=SOME n ==>
   source_lfpMember D n=m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nameNodup(source_lfpNames D) /\ MEM n(source_lfpNames D)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_TABLE_SHAPE;SOURCE_NTH_OPTION_RUN;MEM_EL];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(source_lfpNames D)(source_lfpMember D n)=SOME n` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_MEMBER_SELECTED];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_NTH_FIND_INDEX;injectivity "option"]);;
let SOURCE_LFP_GROUP_ALL_MEMBERS = prove
 (`!D (grp:(kname#kexpr)list) m. source_lfpTableShape D /\ source_lfpWidth D=source_lfpMembers D /\
   (!name. MEM name(MAP FST grp) <=> MEM name(source_lfpNames D)) /\ m<source_lfpWidth D ==>
   ?j p. source_nthOption grp j=SOME p /\ source_lfpMember D(FST p)=m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nthOption(source_lfpNames D)m=SOME(EL m(source_lfpNames D))` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_NTH_OPTION_RUN;GSYM SOURCE_LFP_MEMBERS] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `MEM(EL m(source_lfpNames D))(MAP FST(grp:(kname#kexpr)list))` MP_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];ALL_TAC] THEN
  REWRITE_TAC[MEM_MAP] THEN DISCH_THEN(X_CHOOSE_THEN `p:kname#kexpr` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?j. source_nthOption(grp:(kname#kexpr)list)j=SOME p` (X_CHOOSE_TAC `j:num`) THENL
   [REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN ASM_MESON_TAC[MEM_EXISTS_EL];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`j:num`;`p:kname#kexpr`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_LFP_MEMBER_AT THEN ASM_MESON_TAC[]);;
let source_stored_group_coverage_theorems=[
 "SOURCE_LFP_MEMBER_AT",SOURCE_LFP_MEMBER_AT;
 "SOURCE_LFP_GROUP_ALL_MEMBERS",SOURCE_LFP_GROUP_ALL_MEMBERS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED GROUP COVERAGE VERIFIED] %s\n%!" name)source_stored_group_coverage_theorems;;
