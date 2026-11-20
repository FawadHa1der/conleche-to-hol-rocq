(* The executed constructor crest inherits the same semantic annotation
   context as its parameter/member-hole images. Exact syntactic variable
   lists are unnecessary: the checker already carries iotaGood. *)
open Con_leche;;
open Source_crest_leaf_provenance;;
open Source_iota_fit;;
open Source_type_context;;
open Source_field_sort_semantics;;
let SOURCE_CREST_IOTA_CONTEXT = prove
 (`!S cval env phi d Gamma rho names us ds holes cty crest.
   LENGTH Gamma=d /\ source_frame d crest /\ LENGTH names=LENGTH holes /\
   source_fvarRange cty<=LENGTH(APPEND ds holes) /\ source_bvarBound cty=0 /\
   (!h. MEM h(APPEND ds holes) ==> source_iotaGood S cval env phi d Gamma rho h) /\
   source_nestCrest names us ds holes cty=SOME crest ==>
   source_iotaGood S cval env phi d Gamma rho crest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i ty. MEM(i,ty)(source_fvarLeaves crest) ==>
    ?h. MEM h(APPEND ds holes) /\ MEM(i,ty)(source_fvarLeaves h)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SOURCE_CREST_LEAF_ORIGIN THEN
    MAP_EVERY EXISTS_TAC[`names:kname list`;`us:klevel list`;`cty:kexpr`;`crest:kexpr`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_IOTA_GOOD;SOURCE_CTXOKS;SOURCE_LEAVESGR] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN ASM_MESON_TAC[SOURCE_IOTA_GOOD;SOURCE_CTXOKS;SOURCE_LEAVESGR]);;
let SOURCE_CREST_CHECKED_CONTEXT_TYPE = prove
 (`!S cval env phi r d Gamma rho names us ds holes cty crest ty u.
   SetTheory S /\ source_callsSound S cval env phi r /\ LENGTH Gamma=d /\
   source_frame d crest /\ LENGTH names=LENGTH holes /\
   source_fvarRange cty<=LENGTH(APPEND ds holes) /\ source_bvarBound cty=0 /\
   (!h. MEM h(APPEND ds holes) ==> source_iotaGood S cval env phi d Gamma rho h) /\
   source_nestCrest names us ds holes cty=SOME crest /\ GSat S cval env Gamma phi rho /\
   source_call_infer r env d crest=INR ty /\ source_ensureSort r env d ty=INR u ==>
   source_framedTypeAt S cval env phi rho d crest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_iotaGood S cval env phi d Gamma rho crest` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CREST_IOTA_CONTEXT THEN
    MAP_EVERY EXISTS_TAC[`names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;`cty:kexpr`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `d:num`;`crest:kexpr`;`ty:kexpr`;`u:klevel`;`Gamma:kexpr list`;`rho:num->V`]SOURCE_CHECKED_FIELD_UNIVERSE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_FRAMED_TYPE_AT] THEN
  EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[SOURCE_GRADEDTY] THEN ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU]);;
let source_crest_context_preservation_theorems=[
 "SOURCE_CREST_IOTA_CONTEXT",SOURCE_CREST_IOTA_CONTEXT;
 "SOURCE_CREST_CHECKED_CONTEXT_TYPE",SOURCE_CREST_CHECKED_CONTEXT_TYPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CREST CONTEXT PRESERVATION VERIFIED] %s\n%!" name)source_crest_context_preservation_theorems;;
