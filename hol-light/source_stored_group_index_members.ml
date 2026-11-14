(* Every component of the selected stored mutual block has an exact member
   in the executed group, with its own successful source instantiation. *)
open Con_leche;;
open Source_stored_group_coverage;;
open Source_container_group_indices;;
let SOURCE_LFP_GROUP_INSTANCES = prove
 (`!D env ctx hi n us ds ni ty names grp.
   source_lfpFormerSyntax D env /\ source_lfpTableShape D /\ source_lfpWidth D=source_lfpMembers D /\
   (!name. MEM name(MAP FST grp) <=> MEM name(source_lfpNames D)) /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\
   source_nestGrowGroup ctx hi us ds names[(n,ty)]=INR grp ==>
   !m. m<source_lfpWidth D ==> ?j p cv caps nj.
    source_nthOption grp j=SOME p /\ source_lfpMember D(FST p)=m /\
    source_nthOption(source_lfpNames D)m=SOME(FST p) /\
    source_lfpFormerEntry D env m(FST p)cv caps /\
    source_nestInstType ctx hi(SourceNestKey(FST p)us ds)=INR(nj,SND p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!p. MEM p(grp:(kname#kexpr)list) ==>
    ?nj. source_nestInstType ctx hi(SourceNestKey(FST(p:kname#kexpr))us ds)=INR(nj,SND p)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_GROW_GROUP_INSTANCES THEN
    MAP_EVERY EXISTS_TAC[`names:kname list`;`[(n:kname,ty:kexpr)]`] THEN ASM_REWRITE_TAC[MEM] THEN
    X_GEN_TAC `p:kname#kexpr` THEN DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `ni:num` THEN ASM_REWRITE_TAC[FST;SND];ALL_TAC] THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`grp:(kname#kexpr)list`;`m:num`]SOURCE_LFP_GROUP_ALL_MEMBERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `p:kname#kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `MEM(p:kname#kexpr)grp` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];ALL_TAC] THEN
  SUBGOAL_THEN `MEM(FST(p:kname#kexpr))(source_lfpNames D)` ASSUME_TAC THENL [ASM_MESON_TAC[MEM_MAP];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(source_lfpNames D)m=SOME(FST(p:kname#kexpr))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_MEMBER_SELECTED];ALL_TAC] THEN
  SUBGOAL_THEN `?cv caps. source_lfpFormerEntry D env m(FST(p:kname#kexpr))cv caps`
   (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_SYNTAX];ALL_TAC] THEN
  SUBGOAL_THEN `?nj. source_nestInstType ctx hi(SourceNestKey(FST(p:kname#kexpr))us ds)=INR(nj,SND p)`
   (X_CHOOSE_TAC `nj:num`) THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`j:num`;`p:kname#kexpr`;`cv:constant_val`;`caps:ind_caps`;`nj:num`] THEN ASM_REWRITE_TAC[]);;
let source_stored_group_index_members_theorems=[
 "SOURCE_LFP_GROUP_INSTANCES",SOURCE_LFP_GROUP_INSTANCES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED GROUP INDEX MEMBERS VERIFIED] %s\n%!" name)source_stored_group_index_members_theorems;;
