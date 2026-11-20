(* Frozen index syntax makes the actual semantic member holes independent
   of every valuation slot below the common parameter prefix. *)
open Con_leche;;
open Source_stored_index_base;;
open Source_stored_lfp_data;;
open Source_stored_lfp_signature;;
open Source_container_index_agreement;;
open Source_raw_field_base;;
let SOURCE_LFP_INDICES_BASE = prove
 (`!D env values S phi base base' m. source_lfpFormerSyntax D env /\
   LENGTH(values:V list)=LENGTH(source_lfpParams D) /\ m<source_lfpMembers D ==>
   source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi
    (source_consValues values base)(source_consValues values base')(source_lfpIndices D m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_lfpFormerSyntax D env` THEN REWRITE_TAC[SOURCE_LFP_FORMER_SYNTAX] THEN
  DISCH_THEN(MP_TAC o SPECL[`m:num`;`EL m(source_lfpNames D)`]) THEN
  ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN;GSYM SOURCE_LFP_MEMBERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` ASSUME_TAC)) THEN
  MATCH_MP_TAC SOURCE_LFP_MEMBER_INDEX_BASE THEN MAP_EVERY EXISTS_TAC[`env:kenv`;`EL m(source_lfpNames D)`;`cv:constant_val`;`caps:ind_caps`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_LFP_INDEX_SPACE_BASE = prove
 (`!D env values S phi base base' m. source_lfpFormerSyntax D env /\
   LENGTH(values:V list)=LENGTH(source_lfpParams D) /\ m<source_lfpMembers D ==>
   source_lfpIndexSpace S D phi(source_consValues values base)m=
   source_lfpIndexSpace S D phi(source_consValues values base')m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_LFP_INDEX_SPACE] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM]SOURCE_TELE_EQ_TOWER) THEN MATCH_MP_TAC SOURCE_LFP_INDICES_BASE THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[]);;
let SOURCE_LFP_MEMBER_HOLES_BASE = prove
 (`!D env values S phi base base' X. source_lfpFormerSyntax D env /\
   LENGTH(values:V list)=LENGTH(source_lfpParams D) ==>
   source_memberHoles S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi(source_consValues values base)
    (source_lfpMembers D)(source_lfpIndices D)(source_lfpIndexLevel D phi)X=
   source_memberHoles S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi(source_consValues values base')
    (source_lfpMembers D)(source_lfpIndices D)(source_lfpIndexLevel D phi)X`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_MEMBER_HOLES;LIST_EQ;LENGTH_LIST_OF_SEQ] THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[EL_LIST_OF_SEQ] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM]SOURCE_TELE_EQ_HOLE) THEN MATCH_MP_TAC SOURCE_LFP_INDICES_BASE THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[]);;
let SOURCE_LFP_FRAME_BASE_PREFIX = prove
 (`!D env values S phi base base' X. source_lfpFormerSyntax D env /\
   LENGTH(values:V list)=LENGTH(source_lfpParams D) ==>
   !i. i<LENGTH(source_lfpParams D)+source_lfpMembers D ==>
    source_lfpFrame S D phi(source_consValues values base)X i=source_lfpFrame S D phi(source_consValues values base')X i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_memberHoles S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi(source_consValues values base)
    (source_lfpMembers D)(source_lfpIndices D)(source_lfpIndexLevel D phi)X=
   source_memberHoles S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi(source_consValues values base')
    (source_lfpMembers D)(source_lfpIndices D)(source_lfpIndexLevel D phi)X` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_MEMBER_HOLES_BASE THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_LFP_FRAME] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`APPEND(values:V list)(source_memberHoles S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi(source_consValues values base')
    (source_lfpMembers D)(source_lfpIndices D)(source_lfpIndexLevel D phi)X)`;`0`;`base:num->V`;`base':num->V`]SOURCE_CONS_AGREE_BELOW) THEN
  ASM_REWRITE_TAC[LT;ADD_CLAUSES;LENGTH_APPEND;SOURCE_MEMBER_HOLES_LENGTH;SOURCE_CONS_VALUES_APPEND]);;
let source_stored_base_frames_theorems=[
 "SOURCE_LFP_INDICES_BASE",SOURCE_LFP_INDICES_BASE;
 "SOURCE_LFP_INDEX_SPACE_BASE",SOURCE_LFP_INDEX_SPACE_BASE;
 "SOURCE_LFP_MEMBER_HOLES_BASE",SOURCE_LFP_MEMBER_HOLES_BASE;
 "SOURCE_LFP_FRAME_BASE_PREFIX",SOURCE_LFP_FRAME_BASE_PREFIX];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED BASE FRAMES VERIFIED] %s\n%!" name)source_stored_base_frames_theorems;;
