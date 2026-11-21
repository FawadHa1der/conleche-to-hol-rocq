(* An ancestor hole's true value is the stored carrier family selected
   by its concrete owner. Parameter fit comes from the checked node key. *)
open Con_leche;;
open Source_positivity_tree;;
open Source_positivity_occurrence_lookup;;
open Source_positivity_node_frames;;
open Source_positivity_owner_frame;;
open Source_positivity_owner_hole;;
open Source_positivity_owner_reading;;
open Source_positivity_readback_context;;
open Source_parameter_key_context;;
open Source_fitted_member_reading;;
let SOURCE_POS_OWNER_CARRIER = prove
 (`!S D cval env phi ctx ts rows b i owner h r dt target vars.
   SetTheory S /\ source_lfpFormerRecord S D env cval /\ source_lfpConstructorDomains S D env /\
   source_lfpCtorSyntax D env /\ source_lfpCtorResults D env /\
   (!n. MEM n(MAP FST(source_posGroup(source_posIndexedNode rows owner))) ==> MEM n(source_lfpNames D)) /\
   source_posOwnerOrigin ts ctx rows b i owner /\
   source_nthOption(REVERSE(source_posAnc(source_posIndexedNode rows b)))i=SOME h /\
   source_posNodeFrame r env ctx(source_posIndexedNode rows owner) /\
   source_nestStackClosed(source_posAnc(source_posIndexedNode rows owner)) /\
   ALL(\a. source_bvarBound a=0)(source_ctxParams ctx) /\
   source_lfpKeyContextAt S D env cval phi(source_keyLevels(source_posKey(source_posIndexedNode rows owner)))
    (source_keyArgs(source_posKey(source_posIndexedNode rows owner)))
    (source_hiAt ctx(LENGTH(source_posAnc(source_posIndexedNode rows owner))))vars
    (source_posReadback S cval env phi ctx(source_posAnc(source_posIndexedNode rows owner))dt target) ==>
   source_posReadback S cval env phi ctx(source_posAnc(source_posIndexedNode rows b))dt target
    (source_hiAt ctx(LENGTH(source_posAnc(source_posIndexedNode rows b)))-1-(source_hiAt ctx 0+i))=
   source_lfpHole S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey(source_posIndexedNode rows owner))))
    (source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc(source_posIndexedNode rows owner))))
     (source_keyArgs(source_posKey(source_posIndexedNode rows owner)))
     (source_posReadback S cval env phi ctx(source_posAnc(source_posIndexedNode rows owner))dt target))
    (source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey(source_posIndexedNode rows owner))))
     (source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc(source_posIndexedNode rows owner))))
      (source_keyArgs(source_posKey(source_posIndexedNode rows owner)))
      (source_posReadback S cval env phi ctx(source_posAnc(source_posIndexedNode rows owner))dt target)))
    (source_lfpMember D(source_keyName(source_holeKey h)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`ctx:source_nest_ctx`;
   `ts:source_pos_tree list`;`rows:(source_pos_tree#num#num)list`;`b:num`;`i:num`;`owner:num`;`h:source_nest_hole`;
   `r:source_calls`;`dt:num`;`target:num->V`]SOURCE_POS_OWNER_READING) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL[`ts:source_pos_tree list`;`ctx:source_nest_ctx`;`rows:(source_pos_tree#num#num)list`;
   `b:num`;`i:num`;`owner:num`;`h:source_nest_hole`]SOURCE_POS_OWNER_HOLE_DATA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `p:kname#kexpr` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[SOURCE_HOLEKEY;SOURCE_KEYNAME;SOURCE_KEYLEVELS;SOURCE_KEYARGS] THEN
  MATCH_MP_TAC SOURCE_LFP_FITTED_MEMBER_READING THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[MEM_MAP];MP_TAC(ASSUME `source_lfpKeyContextAt S D env cval phi(source_keyLevels(source_posKey(source_posIndexedNode rows owner)))
    (source_keyArgs(source_posKey(source_posIndexedNode rows owner)))
    (source_hiAt ctx(LENGTH(source_posAnc(source_posIndexedNode rows owner))))vars
    (source_posReadback S cval env phi ctx(source_posAnc(source_posIndexedNode rows owner))dt target)`) THEN
    REWRITE_TAC[SOURCE_LFP_KEY_CONTEXT_AT] THEN MESON_TAC[]]);;
let source_positivity_owner_carrier_theorems=[
 "SOURCE_POS_OWNER_CARRIER",SOURCE_POS_OWNER_CARRIER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY OWNER CARRIER VERIFIED] %s\n%!" name)source_positivity_owner_carrier_theorems;;
