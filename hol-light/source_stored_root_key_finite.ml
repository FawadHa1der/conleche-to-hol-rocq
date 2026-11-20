(* A checked root-stack carrier support can be read beneath the current
   enclosing stack. Only the actual index readings must remain constant. *)
open Con_leche;;
open Source_stored_key_access;;
open Source_stored_key_guards;;
open Source_stored_key_reading;;
open Source_nested_telescope_context;;
open Source_nested_field_leaves;;
open Source_recursive_frame_access;;
open Source_recursive_frame_shift;;
open Source_stored_key_pointfree;;
open Source_stored_finite_carrier;;
open Source_parameter_bound_transport;;
open Source_root_relation_drop;;
let SOURCE_LFP_ROOT_KEY_FINITE_CONCLUSION = prove
 (`!S D env cval m n cv caps phi us ds indices ctx prog hi k ni ty grp rel.
   SetTheory S /\ EnvModel_pred S env cval /\ source_lfpFormerRecord S D env cval /\
   source_lfpConstructorDomains S D env /\ source_lfpCtorSyntax D env /\ source_lfpCtorResults D env /\
   source_lfpFormerEntry D env m n cv caps /\ source_nthOption(source_lfpNames D)m=SOME n /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_ctxFind ctx=Env_find env /\ LENGTH ds=LENGTH(source_lfpParams D) /\ LENGTH indices=ni /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\ ALL(source_frame hi)ds /\
   source_ctxNumParams ctx<=hi /\
   source_nestedTypedOn S cval env phi rel(hi+k)(mkAppN(EConst n us)(APPEND ds indices)) /\
   hi=source_hiAt ctx 0 /\
   ALL(source_constOn S cval env phi rel)(MAP(source_readAt(hi+k))indices) /\
   (!name. MEM name(MAP FST grp) ==> MEM name(source_lfpNames D)) /\
   (!sigma sigma' a. source_dropRel k rel sigma sigma' /\ a<source_lfpMembers D ==>
     source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(cv_lparams cv)us)
      (source_groupKeyFrame S cval env phi hi ds sigma)(source_groupKeyFrame S cval env phi hi ds sigma')(source_lfpIndices D a)) /\
   (!a j. a<source_lfpMembers D /\ j<LENGTH(source_lfpFields D a) ==>
    ?A. (!sigma. source_smallAt S(source_lfpLevel D(Level_substFn phi(cv_lparams cv)us))(A sigma)) /\
     source_parameterBound(source_ctxNumParams ctx)hi A /\
     source_lfpRowSupport S D(Level_substFn phi(cv_lparams cv)us)(source_groupKeyFrame S cval env phi hi ds)grp
      (source_closedOccurrence ctx [] hi)(source_keyValid k rel)(source_dropRel k rel)a j(\sigma X. A sigma)) ==>
   source_nestedFieldConclusion S cval env phi ctx(Level_eval phi(source_ctxSort ctx))prog(hi+k)
    (mkAppN(EConst n us)(APPEND ds indices))(source_closedOccurrence ctx prog(hi+k))rel`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`env:kenv`;`m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;`ctx:source_nest_ctx`;
   `hi:num`;`us:klevel list`;`ds:kexpr list`;`ni:num`;`ty:kexpr`]SOURCE_LFP_KEY_INSTANCE_METADATA) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!rho:num->V. source_framedTypeAt S cval env phi rho(hi+k)(mkAppN(EConst n us)(APPEND ds indices)) ==>
    source_lfpParamSat S D(Level_substFn phi(cv_lparams cv)us)(source_groupKeyFrame S cval env phi hi ds(source_dropFrame k rho))` ASSUME_TAC THENL
   [X_GEN_TAC `rho:num->V` THEN DISCH_TAC THEN
    MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;
     `phi:kname->num`;`rho:num->V`;`us:klevel list`;`ds:kexpr list`;`indices:kexpr list`;`hi:num`;`k:num`]SOURCE_LFP_KEY_CARRIER_READING) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[];MESON_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `!sigma. source_keyValid k rel sigma ==>
    source_lfpParamSat S D(Level_substFn phi(cv_lparams cv)us)(source_groupKeyFrame S cval env phi hi ds sigma)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_KEY_VALID] THEN ASM_MESON_TAC[SOURCE_NESTED_TYPED_ON];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`Level_substFn phi(cv_lparams cv)us`;
   `source_groupKeyFrame S cval env phi hi ds`;`grp:(kname#kexpr)list`;`source_closedOccurrence ctx [] hi`;
   `source_keyValid k rel`;`source_dropRel k rel`;`source_ctxNumParams ctx`;`hi:num`]SOURCE_LFP_FINITE_CARRIER_ACCESS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;LE_REFL];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:(num->V)->V`(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC(LABEL_TAC "carrier_access")))) THEN
  REWRITE_TAC[SOURCE_NESTED_FIELD_CONCLUSION] THEN CONJ_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[SOURCE_FIELD_PT] THEN MAP_EVERY X_GEN_TAC[`rho:num->V`;`rho':num->V`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~st_mem S(st_pt S)(interp S cval env(source_readAt(hi+k)(mkAppN(EConst n us)(APPEND ds indices)))phi rho)` MP_TAC THENL
     [MATCH_MP_TAC SOURCE_LFP_KEY_POINT_FREE THEN MAP_EVERY EXISTS_TAC
       [`D:source_lfp_datum`;`m:num`;`cv:constant_val`;`caps:ind_caps`;`ctx:source_nest_ctx`;`ni:num`;`ty:kexpr`] THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NESTED_TYPED_ON];ASM_REWRITE_TAC[]];ALL_TAC] THEN
  EXISTS_TAC `\rho:num->V. (A:(num->V)->V)(source_dropFrame k rho)` THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_FIELD_ACC_OCC_MONO THEN EXISTS_TAC `source_raiseOccurrence k(source_closedOccurrence ctx [] hi)` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[SOURCE_RAISE_OCCURRENCE] THEN MESON_TAC[SOURCE_OCCURRENCE_ROOT_RAISE];ALL_TAC] THEN
    MATCH_MP_TAC SOURCE_LFP_KEY_FIELD_ACCESS THEN MAP_EVERY EXISTS_TAC[`D:source_lfp_datum`;`m:num`;`cv:constant_val`;`caps:ind_caps`] THEN
    REWRITE_TAC[ASSUME `hi=source_hiAt ctx 0`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `hi=source_hiAt ctx 0`]) THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC[`sigma:num->V`;`idx:V`;`x:V`] THEN STRIP_TAC THEN
    USE_THEN "carrier_access"(MP_TAC o SPECL[`sigma:num->V`;`m:num`;`idx:V`;`x:V`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;SOURCE_LFP_MEMBERS];ASM_REWRITE_TAC[]];
    ASM_MESON_TAC[];
    MATCH_MP_TAC SOURCE_PARAMETER_BOUND_DROP_INVARIANT THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;
let source_stored_root_key_finite_theorems=["SOURCE_LFP_ROOT_KEY_FINITE_CONCLUSION",SOURCE_LFP_ROOT_KEY_FINITE_CONCLUSION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED ROOT KEY FINITE VERIFIED] %s\n%!" name)source_stored_root_key_finite_theorems;;
