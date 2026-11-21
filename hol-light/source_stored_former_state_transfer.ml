(* Conservative installers preserve the constructed former presentation;
   their lookup reflection discharges the visible-member cover. *)
open Con_leche;;
open Source_stored_lfp_state;;
open Source_stored_lfp_names;;
let SOURCE_LFP_FORMER_STATE_TRANSFER = prove
 (`!S env cval next nextval blocks.
   source_lfpFormerState S env cval blocks /\ GradedTransfer S cval env nextval next /\
   source_retainedNames cval env nextval next /\
   (!n cv caps. Env_find next n=SOME(CIIndAll cv caps) ==> Env_find env n=SOME(CIIndAll cv caps)) ==>
   source_lfpFormerState S next nextval blocks`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_FORMER_STATE] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_FORMER_RECORDS_EXTEND THEN
    MAP_EVERY EXISTS_TAC[`env:kenv`;`cval:kname->(kname->num)->V`] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_RETAINED_NAMES;SOURCE_RESOLVED;distinctness "option"];
    UNDISCH_TAC `source_lfpFormerCover env blocks` THEN REWRITE_TAC[SOURCE_LFP_FORMER_COVER] THEN
    ASM_MESON_TAC[]]);;
let source_stored_former_state_transfer_theorems=["SOURCE_LFP_FORMER_STATE_TRANSFER",SOURCE_LFP_FORMER_STATE_TRANSFER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED FORMER STATE TRANSFER VERIFIED] %s\n%!" name)source_stored_former_state_transfer_theorems;;
