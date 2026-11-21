(* The occurrence-indexed positivity derivation preserves its exact raw
   field reading, independently of cache state or a replay identification. *)
open Con_leche;;
open Source_positivity_derivation;;
open Source_semantic_services;;
open Source_type_reduction;;
open Source_type_context;;
let SOURCE_POS_REDUCTION_J = new_recursive_definition source_pos_judgement_RECURSION
 `(!S cval env phi prog dep kb e kind nf.
   source_posReductionJ S cval env phi(SourcePosField prog dep kb e kind nf) <=> source_redClaim S cval env phi dep e nf) /\
  (!S cval env phi prog base n j cur ks nds body.
   source_posReductionJ S cval env phi(SourcePosTele prog base n j cur ks nds body) <=> T) /\
  (!S cval env phi prog hi us ds names holes cs.
   source_posReductionJ S cval env phi(SourcePosCtors prog hi us ds names holes cs) <=> T) /\
  (!S cval env phi prog us ds grp.
   source_posReductionJ S cval env phi(SourcePosFrame prog us ds grp) <=> T)`;;
let SOURCE_POS_DERIV_REDUCTION = prove
 (`!r env ctx j ts. source_posDeriv r env ctx j ts ==>
   !S cval phi. SetTheory S /\ source_callsSound S cval env phi r ==> source_posReductionJ S cval env phi j`,
  MATCH_MP_TAC SOURCE_POS_DERIV_INDUCT THEN REWRITE_TAC[SOURCE_POS_REDUCTION_J] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [COND_CASES_TAC THEN ASM_MESON_TAC[SOURCE_RED_REFL;SOURCE_CALLS_SOUND];
    MATCH_MP_TAC SOURCE_RED_TRANS THEN EXISTS_TAC `EForall a b` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_CALLS_SOUND];MATCH_MP_TAC SOURCE_RED_FORALL_OPEN THEN ASM_MESON_TAC[]];
    ASM_MESON_TAC[SOURCE_CALLS_SOUND];
    ASM_MESON_TAC[SOURCE_CALLS_SOUND];
    ASM_MESON_TAC[SOURCE_CALLS_SOUND]]);;
let SOURCE_POS_FIELD_READING = prove
 (`!S cval env phi r ctx prog dep kb e kind nf ts rho.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_posDeriv r env ctx(SourcePosField prog dep kb e kind nf)ts /\
   source_framedTypeAt S cval env phi rho dep e ==>
   source_framedTypeAt S cval env phi rho dep nf /\
   interp S cval env(source_readAt dep e)phi rho=interp S cval env(source_readAt dep nf)phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_FRAMED_TYPE_AT_RED THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`SourcePosField prog dep kb e kind nf`;`ts:source_pos_tree list`]
    SOURCE_POS_DERIV_REDUCTION) THEN ASM_REWRITE_TAC[SOURCE_POS_REDUCTION_J] THEN ASM_MESON_TAC[]);;
let source_positivity_derivation_reading_theorems=[
 "SOURCE_POS_DERIV_REDUCTION",SOURCE_POS_DERIV_REDUCTION;
 "SOURCE_POS_FIELD_READING",SOURCE_POS_FIELD_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY DERIVATION READING VERIFIED] %s\n%!" name)source_positivity_derivation_reading_theorems;;
