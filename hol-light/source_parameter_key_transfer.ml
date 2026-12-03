(* Actual typed key arguments keep their values and frozen parameter fit
   through the graded constructor installation extension. *)
open Con_leche;;
open Source_parameter_key_context;;
open Source_former_context_transfer;;
open Source_stored_group_relation;;
open Recursor_transfer;;
let SOURCE_GRADED_KEY_VALUES_TRANSFER = prove
 (`!S cval env next out phi hi rho ds.
   GradedTransfer S cval env next out /\
   ALL(\e. GradedDenoted S cval env(source_readAt hi e)phi rho)ds ==>
   MAP(\e. interp S next out(source_readAt hi e)phi rho)ds=
   MAP(\e. interp S cval env(source_readAt hi e)phi rho)ds`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN
  MP_TAC(SPECL[`source_readAt hi e`;`phi:kname->num`;`rho:num->V`]
   (REWRITE_RULE[GradedTransfer](ASSUME `GradedTransfer S cval env next out`))) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[ALL_MEM];MESON_TAC[]]);;
let SOURCE_LFP_KEY_CONTEXT_TRANSFER = prove
 (`!S D cval env next out phi us ds hi vars rho.
   GradedTransfer S cval env next out /\ source_lfpKeyContextAt S D env cval phi us ds hi vars rho ==>
   source_lfpKeyContextAt S D out next phi us ds hi vars rho /\
   source_groupKeyFrame S next out phi hi ds rho=source_groupKeyFrame S cval env phi hi ds rho`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_KEY_CONTEXT_AT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\e. GradedDenoted S cval env(source_readAt hi e)phi rho)(ds:kexpr list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`next:kname->(kname->num)->V`;
   `out:kenv`;`phi:kname->num`;`hi:num`;`rho:num->V`;`ds:kexpr list`]SOURCE_GRADED_KEY_VALUES_TRANSFER) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  SUBGOAL_THEN `source_groupKeyFrame S next out phi hi ds rho=source_groupKeyFrame S cval env phi hi ds rho`
   ASSUME_TAC THENL [ASM_REWRITE_TAC[SOURCE_GROUP_KEY_FRAME];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_GSAT_GRADED_TRANSFER THEN MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN
    SUBGOAL_THEN `source_frame hi e /\ source_knownVariables vars e /\
     GradedDenoted S cval env(source_readAt hi e)phi rho` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL[`source_readAt hi e`;`phi:kname->num`;`rho:num->V`]
     (REWRITE_RULE[GradedTransfer](ASSUME `GradedTransfer S cval env next out`))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;MESON_TAC[]]]);;
let source_parameter_key_transfer_theorems=[
 "SOURCE_GRADED_KEY_VALUES_TRANSFER",SOURCE_GRADED_KEY_VALUES_TRANSFER;
 "SOURCE_LFP_KEY_CONTEXT_TRANSFER",SOURCE_LFP_KEY_CONTEXT_TRANSFER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PARAMETER KEY TRANSFER VERIFIED] %s\n%!" name)source_parameter_key_transfer_theorems;;
