(* The checked installed-root readback equation fixes the actual target's
   parameter vector, even when its depth includes constructor fields. *)
open Con_leche;;
open Source_positivity_root_parameter_values;;
open Source_root_readback_identity;;
open Source_prefix_values;;
open Source_stored_lfp_data;;
open Source_member_holes;;
open Source_hole_frames;;
open Source_nest_records;;
let SOURCE_POS_AMBIENT_ROOT_PARAMETERS = prove
 (`!S D cval env phi rootPhi ctx holes dt target initial values base X.
   source_boundVariables(APPEND(source_ctxParams ctx)holes) /\
   LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx /\
   source_lfpNames D=source_ctxNames ctx /\ LENGTH values=source_ctxNumParams ctx /\
   initial=source_consValues values base /\
   source_posReadback S cval env phi ctx[]dt target=source_lfpFrame S D rootPhi initial X ==>
   MAP(\a. interp S cval env(source_readAt dt a)phi target)(source_ctxParams ctx)=values`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`ctx:source_nest_ctx`;
   `[]:source_nest_hole list`;`holes:kexpr list`;`dt:num`;`target:num->V`;
   `source_posReadback S cval env phi ctx[]dt target`]SOURCE_POS_ROOT_PARAMETER_VALUES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SOURCE_AGREE_OFF];REWRITE_TAC[LENGTH] THEN DISCH_THEN(fun th->REWRITE_TAC[GSYM th])] THEN
  MP_TAC(SPECL[`source_ctxParams ctx`;`holes:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;
   `env:kenv`;`phi:kname->num`;`source_hiAt ctx 0`;`source_posReadback S cval env phi ctx[]dt target`]
   SOURCE_BOUND_PARAMETER_VALUES) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ASSUME `LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx`;
   ASSUME `source_posReadback S cval env phi ctx[]dt target=source_lfpFrame S D rootPhi initial X`;
   SOURCE_LFP_FRAME;ASSUME `initial=source_consValues values base`] THEN
  MP_TAC(SPECL[`values:V list`;
   `source_memberHoles S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)rootPhi(source_consValues values base)
     (source_lfpMembers D)(source_lfpIndices D)(source_lfpIndexLevel D rootPhi)X`;
   `base:num->V`;`source_ctxNumParams ctx`]SOURCE_PREFIX_PARAMETER_VALUES) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
   REWRITE_TAC[SOURCE_MEMBER_HOLES_LENGTH;SOURCE_LFP_MEMBERS;ASSUME `source_lfpNames D=source_ctxNames ctx`;
    SOURCE_HI_AT;ADD_CLAUSES]]);;
let source_positivity_ambient_root_parameters_theorems=["SOURCE_POS_AMBIENT_ROOT_PARAMETERS",SOURCE_POS_AMBIENT_ROOT_PARAMETERS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY AMBIENT ROOT PARAMETERS VERIFIED] %s\n%!" name)source_positivity_ambient_root_parameters_theorems;;
