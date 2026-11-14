(* Complete point-free accessibility frame construction for an executed
   mutual group.  Both the empty-constructor and first-constructor count
   branches are discharged from the persistent, constructed companions. *)
open Con_leche;;
open Source_stored_lfp_domain_state;;
open Source_stored_container_parameters;;
open Source_stored_group_occurrences;;
let SOURCE_STORED_GROUP_ACCESS_FRAME = prove
 (`!S env cval blocks ctx prog n cv caps us ds ty grp np cs rel phi.
   SetTheory S /\ source_lfpFormerState S env cval blocks /\
   source_lfpShapeCoverage blocks /\ source_lfpConstructorCoverage S env blocks /\
   source_ctxFind ctx=Env_find env /\ Env_find env n=SOME(CIIndAll cv caps) /\
   source_nestContainer ctx n=SOME(np,cs) /\ LENGTH ds=np /\
   source_nestGrowGroup ctx(source_hiAt ctx(LENGTH prog))us ds(source_nestFrameMates ctx n)[(n,ty)]=INR grp /\
   source_occPtFree S(source_closedOccurrence ctx prog(source_hiAt ctx(LENGTH prog)))rel ==>
   ?D. MEM D blocks /\ source_lfpFormerRecord S D env cval /\ source_lfpTableShape D /\
    source_lfpConstructorDomains S D env /\ LENGTH ds=LENGTH(source_lfpParams D) /\
    (!name. MEM name(MAP FST grp) <=> MEM name(source_lfpNames D)) /\
    (!psi. ~(source_lfpLevel D psi=0) ==>
     source_occPtFree S
      (source_closedOccurrence ctx
       (APPEND(REVERSE(source_groupNews us ds(source_hiAt ctx(LENGTH prog))grp))prog)
       (source_hiAt ctx(LENGTH prog)+LENGTH grp))
      (source_lfpGroupRel S D psi grp
       (source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH prog))ds)rel))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
    `ctx:source_nest_ctx`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;`source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;
    `us:klevel list`;`ds:kexpr list`;`ty:kexpr`;`grp:(kname#kexpr)list`]SOURCE_STORED_GROUP_SELECTED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `D:source_lfp_datum` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_lfpTableShape D /\ source_lfpConstructorDomains S D env /\
    source_lfpFormerSyntax D env /\ source_lfpWidth D=source_lfpMembers D` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_SHAPE_COVERAGE;SOURCE_LFP_CONSTRUCTOR_COVERAGE;SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  SUBGOAL_THEN `MEM n(MAP FST(grp:(kname#kexpr)list))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_nestFrameMates ctx n`;`ctx:source_nest_ctx`;
      `source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;`us:klevel list`;`ds:kexpr list`;
      `[(n:kname,ty:kexpr)]`;`grp:(kname#kexpr)list`]SOURCE_NEST_GROW_GROUP_NAMES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(fun th -> REWRITE_TAC[th;MAP;FST;APPEND;MEM])];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(source_lfpNames D)(source_lfpMember D n)=SOME n /\
    source_lfpMember D n<source_lfpMembers D` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_MEMBER_SELECTED];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpFormerEntry D env(source_lfpMember D n)n cv caps` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_SYNTAX_LOOKUP];ALL_TAC] THEN
  SUBGOAL_THEN `np=LENGTH(source_lfpParams D)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_STORED_CONTAINER_PARAMETERS THEN
    MAP_EVERY EXISTS_TAC[`S:st_ops`;`env:kenv`;`ctx:source_nest_ctx`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;
      `source_lfpMember D n`;`cs:(constant_val#num)list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  EXISTS_TAC `D:source_lfp_datum` THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `psi:kname->num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_closedOccurrence ctx
      (APPEND(REVERSE(source_groupNews us ds(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))grp))prog)
      (source_hiAt ctx(LENGTH prog)+LENGTH grp)=
    source_lfpGroupOccurrence D grp(source_closedOccurrence ctx prog(source_hiAt ctx(LENGTH prog)))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN MATCH_MP_TAC SOURCE_LFP_GROUP_OCCURRENCE_SOURCE THEN
    EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_LFP_GROUP_REL_POINT_FREE THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_stored_group_access_theorems=["SOURCE_STORED_GROUP_ACCESS_FRAME",SOURCE_STORED_GROUP_ACCESS_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED GROUP ACCESS VERIFIED] %s\n%!" name)source_stored_group_access_theorems;;
