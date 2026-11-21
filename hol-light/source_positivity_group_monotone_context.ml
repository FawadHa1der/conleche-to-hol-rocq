(* The actual positivity group's reversed hole extension has the directed
   context required by its constructor and nested-field derivations. *)
open Con_leche;;
open Source_positivity_tree;;
open Source_positivity_monotone_context;;
open Source_stored_group_monotone_relation;;
open Source_stored_group_occurrences;;
open Source_stored_group_closed_agreement;;
open Source_stored_lfp_state;;
let SOURCE_POS_GROUP_MONO_CONTEXT = prove
 (`!S D env cval ctx prog us ds grp psi key rel hi.
   SetTheory S /\ source_lfpFormerRecord S D env cval /\ source_ctxFind ctx=Env_find env /\
   (!name. MEM name(MAP FST grp) ==> MEM name(source_lfpNames D)) /\ LENGTH ds=LENGTH(source_lfpParams D) /\
   hi=source_hiAt ctx(LENGTH prog) /\ source_ctxNumParams ctx<=hi /\
   (!rho rho'. rel rho rho' ==> !m. m<source_lfpWidth D ==>
    source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)psi(key rho)(key rho')(source_lfpIndices D m)) /\
   source_posMonoContext S ctx prog hi rel ==>
   source_posMonoContext S ctx(source_posGroupStack ctx prog us ds grp)(hi+LENGTH grp)
    (source_lfpGroupMonoRel S D psi grp key rel)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_hiAt ctx(LENGTH(source_posGroupStack ctx prog us ds grp))=hi+LENGTH(grp:(kname#kexpr)list)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_POS_GROUP_STACK;LENGTH_APPEND;LENGTH_REVERSE;LENGTH_MAP;SOURCE_HI_AT] THEN
    REWRITE_TAC[ADD_ASSOC] THEN MESON_TAC[ADD_ASSOC;ADD_SYM];ALL_TAC] THEN
  SUBGOAL_THEN `source_closedOccurrence ctx(source_posGroupStack ctx prog us ds grp)(hi+LENGTH(grp:(kname#kexpr)list))=
    source_lfpGroupOccurrence D grp(source_closedOccurrence ctx prog hi)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_POS_GROUP_STACK;GSYM SOURCE_GROUP_NEWS] THEN REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
    MATCH_MP_TAC SOURCE_LFP_GROUP_OCCURRENCE_SOURCE THEN EXISTS_TAC `env:kenv` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  UNDISCH_TAC `source_posMonoContext S ctx prog hi rel` THEN REWRITE_TAC[SOURCE_POS_MONO_CONTEXT] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_POS_MONO_CONTEXT;LE_REFL] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `source_agreesOff(source_lfpGroupRel S D psi grp key rel)(source_closedHoles(hi+LENGTH grp)(source_ctxNumParams ctx)(hi+LENGTH grp))` MP_TAC THENL
     [MATCH_MP_TAC SOURCE_LFP_GROUP_CLOSED_REL THEN ASM_MESON_TAC[];
      ASM_REWRITE_TAC[SOURCE_AGREES_OFF] THEN MESON_TAC[SOURCE_LFP_GROUP_MONO_REL_FORGET]];
    MATCH_MP_TAC SOURCE_LFP_GROUP_MONO_OCC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD]]);;
let source_positivity_group_monotone_context_theorems=["SOURCE_POS_GROUP_MONO_CONTEXT",SOURCE_POS_GROUP_MONO_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY GROUP MONOTONE CONTEXT VERIFIED] %s\n%!" name)source_positivity_group_monotone_context_theorems;;
