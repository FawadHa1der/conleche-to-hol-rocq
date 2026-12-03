(* Semantic records and concrete expansion scope are preserved separately;
   the actual installer supplies the target scope from its source guards. *)
open Con_leche;;
open Source_container_lfp_state;;
open Source_stored_lfp_state;;
open Source_stored_lfp_names;;
open Source_resolution_reading;;
open Source_resolution_syntax;;
open Source_declaration_checks;;
let SOURCE_LFP_CONTAINER_FORMER_STATE_TRANSFER = prove
 (`!S env cval next nextval blocks.
   source_lfpContainerFormerState S env cval blocks /\ GradedTransfer S cval env nextval next /\
   source_retainedNames cval env nextval next /\ source_posExpansionScope next blocks [] ==>
   source_lfpContainerFormerState S next nextval blocks`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_CONTAINER_FORMER_STATE] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_LFP_FORMER_RECORDS_EXTEND THEN
  MAP_EVERY EXISTS_TAC[`env:kenv`;`cval:kname->(kname->num)->V`] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_RETAINED_NAMES;SOURCE_RESOLVED;distinctness "option"]);;
let source_container_state_transfer_theorems=["SOURCE_LFP_CONTAINER_FORMER_STATE_TRANSFER",SOURCE_LFP_CONTAINER_FORMER_STATE_TRANSFER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER STATE TRANSFER VERIFIED] %s\n%!" name)source_container_state_transfer_theorems;;
