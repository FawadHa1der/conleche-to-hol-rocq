(* The actual inferred root crest retains one concrete annotated binding
   list across every pair of candidate valuations. *)
open Con_leche;;
open Source_crest_checked;;
open Source_variable_type_context;;
open Source_nested_variable_types;;
let SOURCE_CHECKED_VARIABLE_CREST = prove
 (`!S cval env phi r names us ds holes cty crest ty u rho.
   SetTheory S /\ source_callsSound S cval env phi r /\ LENGTH names=LENGTH holes /\
   source_fvarRange cty<=LENGTH(APPEND ds holes) /\ source_bvarBound cty=0 /\
   source_boundVariables(APPEND ds holes) /\
   GSat S cval env(source_variableContext(APPEND ds holes))phi rho /\
   source_nestCrest names us ds holes cty=SOME crest /\
   source_call_infer r env(LENGTH(APPEND ds holes))crest=INR ty /\
   source_ensureSort r env(LENGTH(APPEND ds holes))ty=INR u ==>
   source_variableTypeAt S cval env phi rho(APPEND ds holes)crest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_framedTypeAt S cval env phi rho(LENGTH(APPEND(ds:kexpr list)holes))crest`
   ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CHECKED_CREST_TYPE THEN MAP_EVERY EXISTS_TAC
     [`r:source_calls`;`names:kname list`;`us:klevel list`;`cty:kexpr`;`ty:kexpr`;`u:klevel`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_VARIABLE_TYPE_AT] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CREST_KNOWN THEN MAP_EVERY EXISTS_TAC
     [`names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;`cty:kexpr`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_BOUND_VARIABLES_SELF];
    ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_GRADE];
    ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_GRADE]]);;
let SOURCE_CHECKED_RELATED_CREST = prove
 (`!S cval env phi r names us ds holes cty crest ty u hi rel.
   SetTheory S /\ source_callsSound S cval env phi r /\ LENGTH names=LENGTH holes /\
   hi=LENGTH(APPEND ds holes) /\ source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_boundVariables(APPEND ds holes) /\
   (!rho rho'. rel rho rho' ==>
    GSat S cval env(source_variableContext(APPEND ds holes))phi rho /\
    GSat S cval env(source_variableContext(APPEND ds holes))phi rho') /\
   source_nestCrest names us ds holes cty=SOME crest /\
   source_call_infer r env hi crest=INR ty /\ source_ensureSort r env hi ty=INR u ==>
   source_nestedVariableTypes S cval env phi rel hi crest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_NESTED_VARIABLE_TYPES] THEN
  EXISTS_TAC `APPEND(ds:kexpr list)holes` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC[`rho:num->V`;`rho':num->V`] THEN DISCH_TAC THEN
  CONJ_TAC THEN MATCH_MP_TAC SOURCE_CHECKED_VARIABLE_CREST THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`names:kname list`;`us:klevel list`;`cty:kexpr`;`ty:kexpr`;`u:klevel`] THEN
  ASM_REWRITE_TAC[LE_0] THEN ASM_MESON_TAC[]);;
let source_root_variable_crest_theorems=[
 "SOURCE_CHECKED_VARIABLE_CREST",SOURCE_CHECKED_VARIABLE_CREST;
 "SOURCE_CHECKED_RELATED_CREST",SOURCE_CHECKED_RELATED_CREST];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ROOT VARIABLE CREST VERIFIED] %s\n%!" name)source_root_variable_crest_theorems;;
