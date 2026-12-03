(* Concrete positive-container coverage supplies the selected mutual group. *)
open Con_leche;;
open Source_stored_prior_group;;
open Source_container_prior_records;;
let SOURCE_LFP_CONTAINER_PRIOR_GROUP_SELECTED = prove
 (`!S prior env cval blocks ctx n cv caps hi us ds ty grp np cs.
   source_lfpStoredRecords S env cval blocks /\ source_lfpPriorContainerCover prior env blocks /\
   source_targetCtorsOf env n=SOME(np,cs) /\ 0<np /\
   source_lookupGrowth prior env /\ source_resolved prior n /\ source_ctxFind ctx=Env_find env /\
   Env_find env n=SOME(CIIndAll cv caps) /\
   source_nestGrowGroup ctx hi us ds(source_nestFrameMates ctx n)[(n,ty)]=INR grp ==>
   ?D m. MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME n /\
    source_lfpFormerRecord S D env cval /\ source_lfpConstructorDomains S D env /\
    source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
    source_lfpFormerEntry D env m n cv caps /\ cv_lparams cv=source_lfpLparams D /\
    caps_all caps=source_lfpNames D /\ caps_nparams caps=LENGTH(source_lfpParams D) /\
    (!name. MEM name(MAP FST grp) <=> MEM name(source_lfpNames D)) /\
    (!name. MEM name(MAP FST grp) ==>
      source_nthOption(source_lfpNames D)(source_lfpMember D name)=SOME name /\
      source_lfpMember D name<source_lfpWidth D /\
      source_nestArity ctx name=LENGTH(source_lfpParams D)+LENGTH(source_lfpIndices D(source_lfpMember D name)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`prior:kenv`;`env:kenv`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
    `n:kname`;`cv:constant_val`;`caps:ind_caps`;`np:num`;`cs:(constant_val#num)list`]SOURCE_LFP_CONTAINER_PRIOR_RECORD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:source_lfp_datum`(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC[`D:source_lfp_datum`;`m:num`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`ctx:source_nest_ctx`;
    `n:kname`;`cv:constant_val`;`caps:ind_caps`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`ty:kexpr`;
    `grp:(kname#kexpr)list`;`m:num`]SOURCE_LFP_LOCAL_GROUP_SELECTED) THEN ASM_REWRITE_TAC[]);;
let source_container_prior_group_theorems=[
 "SOURCE_LFP_CONTAINER_PRIOR_GROUP_SELECTED",SOURCE_LFP_CONTAINER_PRIOR_GROUP_SELECTED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER PRIOR GROUP VERIFIED] %s\n%!" name)source_container_prior_group_theorems;;
