(* The frozen former signature bounds its raw index domains by the actual
   common parameter prefix. Every lower valuation base is irrelevant. *)
open Con_leche;;
open Source_container_raw_indices;;
open Source_container_index_agreement;;
open Source_field_parameter_syntax;;
open Source_stored_lfp_signature;;
let SOURCE_TELE_EQ_REFL = prove
 (`!fs S cval env phi rho. source_teleEq S cval env phi rho rho fs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_TELE_EQ]);;
let SOURCE_LFP_MEMBER_INDEX_BOUNDS = prove
 (`!D env m n cv caps. source_lfpFormerEntry D env m n cv caps ==>
   source_rawTelescopeBounds 0(LENGTH(source_lfpParams D))(source_lfpIndices D m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_FORMER_ENTRY;SOURCE_CLOSED_WITH_PARAMS] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_lfpOwnParams D m`;`source_lfpIndices D m`;`ESort(source_formerSort cv)`;`0`]
    SOURCE_PARAMETER_TAIL_FIELD_BOUNDS) THEN ASM_REWRITE_TAC[LE_0]);;
let SOURCE_LFP_MEMBER_INDEX_BASE = prove
 (`!D env m n cv caps values S phi base base'. source_lfpFormerEntry D env m n cv caps /\
   LENGTH(values:V list)=LENGTH(source_lfpParams D) ==>
   source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi
    (source_consValues values base)(source_consValues values base')(source_lfpIndices D m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_lfpIndices D m`;`values:V list`;`values:V list`;`S:st_ops`;`source_lfpFrozenValues D`;`source_lfpFrozenEnv D`;
   `phi:kname->num`;`base:num->V`;`base':num->V`;`base:num->V`;`base:num->V`]SOURCE_TELE_EQ_RAW_BASE) THEN
  ASM_REWRITE_TAC[SOURCE_TELE_EQ_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_MESON_TAC[SOURCE_LFP_MEMBER_INDEX_BOUNDS]);;
let source_stored_index_base_theorems=[
 "SOURCE_TELE_EQ_REFL",SOURCE_TELE_EQ_REFL;
 "SOURCE_LFP_MEMBER_INDEX_BOUNDS",SOURCE_LFP_MEMBER_INDEX_BOUNDS;
 "SOURCE_LFP_MEMBER_INDEX_BASE",SOURCE_LFP_MEMBER_INDEX_BASE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED INDEX BASE VERIFIED] %s\n%!" name)source_stored_index_base_theorems;;
