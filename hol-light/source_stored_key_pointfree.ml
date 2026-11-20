(* The executed N3 universe comparison makes a positive nested container
   point-free at its actual key, using the primitive carrier's typed fibres. *)
open Con_leche;;
open Source_stored_key_reading;;
open Source_container_instance_sort;;
open Source_recursive_candidate_relation;;
let SOURCE_LFP_KEY_INSTANCE_METADATA = prove
 (`!D env m n cv caps ctx hi us ds ni ty.
   source_lfpFormerEntry D env m n cv caps /\ source_ctxFind ctx=Env_find env /\
   LENGTH ds=LENGTH(source_lfpParams D) /\ source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) ==>
   LENGTH us=LENGTH(cv_lparams cv) /\ ni=LENGTH(source_lfpIndices D m) /\
   (!phi. source_lfpLevel D(Level_substFn phi(cv_lparams cv)us)=Level_eval phi(source_ctxSort ctx))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`env:kenv`;`hi:num`;`n:kname`;`us:klevel list`;`ds:kexpr list`;
   `cv:constant_val`;`caps:ind_caps`;`source_lfpOwnParams D m`;`source_lfpIndices D m`;`source_formerSort cv`;`ni:num`;`ty:kexpr`]
    SOURCE_CONTAINER_INSTANCE_ARITY) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY];STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_LFP_INSTANCE_SORT THEN MAP_EVERY EXISTS_TAC
   [`m:num`;`n:kname`;`caps:ind_caps`;`env:kenv`;`hi:num`;`ds:kexpr list`;`ni:num`;`ty:kexpr`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_LFP_KEY_POINT_FREE = prove
 (`!S D env cval m n cv caps phi rho us ds indices ctx hi k ni ty.
   SetTheory S /\ EnvModel_pred S env cval /\ source_lfpFormerRecord S D env cval /\
   source_lfpConstructorDomains S D env /\ source_lfpCtorSyntax D env /\ source_lfpCtorResults D env /\
   source_lfpFormerEntry D env m n cv caps /\ source_nthOption(source_lfpNames D)m=SOME n /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_ctxFind ctx=Env_find env /\ LENGTH ds=LENGTH(source_lfpParams D) /\ LENGTH indices=ni /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\ ALL(source_frame hi)ds /\
   source_framedTypeAt S cval env phi rho(hi+k)(mkAppN(EConst n us)(APPEND ds indices)) /\
   ~(Level_eval phi(source_ctxSort ctx)=0) ==>
   ~st_mem S(st_pt S)(interp S cval env(source_readAt(hi+k)(mkAppN(EConst n us)(APPEND ds indices)))phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`env:kenv`;`m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;`ctx:source_nest_ctx`;
   `hi:num`;`us:klevel list`;`ds:kexpr list`;`ni:num`;`ty:kexpr`]SOURCE_LFP_KEY_INSTANCE_METADATA) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;
   `phi:kname->num`;`rho:num->V`;`us:klevel list`;`ds:kexpr list`;`indices:kexpr list`;`hi:num`;`k:num`]SOURCE_LFP_KEY_CARRIER_READING) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[];STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_FAMILY_POINT_FREE THEN MAP_EVERY EXISTS_TAC
   [`source_lfpLevel D(Level_substFn phi(cv_lparams cv)us)`;`source_lfpWidth D`;
    `source_lfpIndexSpace S D(Level_substFn phi(cv_lparams cv)us)(source_groupKeyFrame S cval env phi hi ds(source_dropFrame k rho))`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`Level_substFn phi(cv_lparams cv)us`;
     `source_groupKeyFrame S cval env phi hi ds(source_dropFrame k rho)`]SOURCE_LFP_CARRIER_TYPED) THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_NTH_OPTION_RUN;SOURCE_LFP_MEMBERS]]);;
let source_stored_key_pointfree_theorems=[
 "SOURCE_LFP_KEY_INSTANCE_METADATA",SOURCE_LFP_KEY_INSTANCE_METADATA;
 "SOURCE_LFP_KEY_POINT_FREE",SOURCE_LFP_KEY_POINT_FREE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED KEY POINTFREE VERIFIED] %s\n%!" name)source_stored_key_pointfree_theorems;;
