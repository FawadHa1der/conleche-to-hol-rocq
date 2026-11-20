(* The real reversed group-hole extension satisfies the relation invariant
   required by the recursive field callback for every candidate tuple. *)
open Con_leche;;
open Source_stored_group_occurrences;;
open Source_stored_group_closed_agreement;;
open Source_nested_telescope_context;;
open Source_stored_lfp_state;;
let SOURCE_LFP_GROUP_RELATION_FRAME = prove
 (`!S D env cval ctx prog us ds grp psi key rel hi next.
   SetTheory S /\ source_lfpFormerRecord S D env cval /\ source_ctxFind ctx=Env_find env /\
   (!name. MEM name(MAP FST grp) ==> MEM name(source_lfpNames D)) /\ LENGTH ds=LENGTH(source_lfpParams D) /\
   hi=source_hiAt ctx(LENGTH(prog:source_nest_hole list)) /\ source_ctxNumParams ctx<=hi /\
   next=APPEND(REVERSE(source_groupNews us ds hi grp))prog /\
   source_nestedRelationFrame S ctx(source_lfpLevel D psi)prog hi rel ==>
   source_nestedRelationFrame S ctx(source_lfpLevel D psi)next(hi+LENGTH grp)(source_lfpGroupRel S D psi grp key rel)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_hiAt ctx(LENGTH(next:source_nest_hole list))=hi+LENGTH(grp:(kname#kexpr)list)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH_REVERSE;SOURCE_GROUP_NEWS_LENGTH;SOURCE_HI_AT] THEN
    REWRITE_TAC[ADD_ASSOC] THEN MESON_TAC[ADD_ASSOC;ADD_SYM];ALL_TAC] THEN
  SUBGOAL_THEN `source_closedOccurrence ctx next(hi+LENGTH(grp:(kname#kexpr)list))=
    source_lfpGroupOccurrence D grp(source_closedOccurrence ctx prog hi)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
    MATCH_MP_TAC SOURCE_LFP_GROUP_OCCURRENCE_SOURCE THEN EXISTS_TAC `env:kenv` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  UNDISCH_TAC `source_nestedRelationFrame S ctx(source_lfpLevel D psi)prog hi rel` THEN
  REWRITE_TAC[SOURCE_NESTED_RELATION_FRAME] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_NESTED_RELATION_FRAME;LE_REFL] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_GROUP_CLOSED_REL THEN ASM_MESON_TAC[];
    DISCH_TAC THEN MATCH_MP_TAC SOURCE_LFP_GROUP_REL_POINT_FREE THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD];
    MATCH_MP_TAC SOURCE_LFP_GROUP_REL_SYMM THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_LFP_GROUP_REL_LEFT_REFL THEN ASM_REWRITE_TAC[]]);;
let source_stored_group_relation_frame_theorems=["SOURCE_LFP_GROUP_RELATION_FRAME",SOURCE_LFP_GROUP_RELATION_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED GROUP RELATION FRAME VERIFIED] %s\n%!" name)source_stored_group_relation_frame_theorems;;
