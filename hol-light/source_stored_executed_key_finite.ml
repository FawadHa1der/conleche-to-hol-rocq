(* The actual grown mutual group supplies every index-domain agreement;
   only its constructor-row induction result remains to build the field. *)
open Con_leche;;
open Source_stored_key_finite;;
open Source_stored_key_agreement;;
open Source_stored_lfp_state;;
open Source_stored_lfp_signature;;
let SOURCE_LFP_EXECUTED_KEY_FINITE_CONCLUSION = prove
 (`!S D env cval m n cv caps phi us ds indices ctx prog hi k ni ty grp rel blocks names.
   SetTheory S /\ EnvModel_pred S env cval /\ source_lfpFormerRecord S D env cval /\
   source_lfpConstructorDomains S D env /\ source_lfpCtorSyntax D env /\ source_lfpCtorResults D env /\
   source_lfpFormerEntry D env m n cv caps /\ source_nthOption(source_lfpNames D)m=SOME n /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_ctxFind ctx=Env_find env /\ LENGTH ds=LENGTH(source_lfpParams D) /\ LENGTH indices=ni /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\ ALL(source_frame hi)ds /\
   source_ctxNumParams ctx<=hi /\
   source_nestedTypedOn S cval env phi rel(hi+k)(mkAppN(EConst n us)(APPEND ds indices)) /\
   source_agreesOff rel(source_closedHoles(hi+k)(source_ctxNumParams ctx)hi) /\
   ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)hi a)indices /\
   (!name. MEM name(MAP FST grp) <=> MEM name(source_lfpNames D)) /\
   source_lfpSupportedState S env cval blocks /\ MEM D blocks /\ source_lfpTableShape D /\ source_envScoped env /\
   source_nestGrowGroup ctx hi us ds names[(n,ty)]=INR grp /\
   (!a j. a<source_lfpMembers D /\ j<LENGTH(source_lfpFields D a) ==>
    ?A. (!sigma. source_smallAt S(source_lfpLevel D(Level_substFn phi(cv_lparams cv)us))(A sigma)) /\
     source_parameterBound(source_ctxNumParams ctx)hi A /\
     source_lfpRowSupport S D(Level_substFn phi(cv_lparams cv)us)(source_groupKeyFrame S cval env phi hi ds)grp
      (source_closedOccurrence ctx prog hi)(source_keyValid k rel)(source_dropRel k rel)a j(\sigma X. A sigma)) ==>
   source_nestedFieldConclusion S cval env phi ctx(Level_eval phi(source_ctxSort ctx))prog(hi+k)
    (mkAppN(EConst n us)(APPEND ds indices))(source_closedOccurrence ctx prog(hi+k))rel`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `cv_lparams cv=source_lfpLparams D /\ source_lfpWidth D=source_lfpMembers D` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_ENTRY;SOURCE_LFP_LEVEL_PARAMS_LOOKUP];ALL_TAC] THEN
  SUBGOAL_THEN `!sigma sigma' a. source_dropRel k rel sigma sigma' /\ a<source_lfpMembers D ==>
     source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(cv_lparams cv)us)
      (source_groupKeyFrame S cval env phi hi ds sigma)(source_groupKeyFrame S cval env phi hi ds sigma')(source_lfpIndices D a)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
     `D:source_lfp_datum`;`ctx:source_nest_ctx`;`hi:num`;`k:num`;`n:kname`;`us:klevel list`;`ds:kexpr list`;`ni:num`;`ty:kexpr`;
     `names:kname list`;`grp:(kname#kexpr)list`;`phi:kname->num`;`rel:(num->V)->(num->V)->bool`]SOURCE_LFP_GROUP_DROPPED_INDEX_AGREEMENT) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;
    `phi:kname->num`;`us:klevel list`;`ds:kexpr list`;`indices:kexpr list`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
    `hi:num`;`k:num`;`ni:num`;`ty:kexpr`;`grp:(kname#kexpr)list`;`rel:(num->V)->(num->V)->bool`]SOURCE_LFP_KEY_FINITE_CONCLUSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];REWRITE_TAC[]]);;
let source_stored_executed_key_finite_theorems=["SOURCE_LFP_EXECUTED_KEY_FINITE_CONCLUSION",SOURCE_LFP_EXECUTED_KEY_FINITE_CONCLUSION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED EXECUTED KEY FINITE VERIFIED] %s\n%!" name)source_stored_executed_key_finite_theorems;;
