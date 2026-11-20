(* The outside-class index count is obtained by the actual source
   instantiation and piBinders run on the stored raw former signature. *)
open Con_leche;;
open Source_stored_lfp_signature;;
open Source_container_index_instances;;
open Source_universe_telescope;;
open Source_target_major;;
let SOURCE_TARGET_OUTSIDE_INSTANCE_PARTS = prove
 (`!env n us args cv caps ni s.
   Env_find env n=SOME(CIIndAll cv caps) /\ source_targetOutsideInst env n us args=INR(ni,s) ==>
   ?ty bs. source_instPisWith args(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME ty /\
    source_piBinders ty=(bs,ESort s) /\ ni=LENGTH bs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_targetOutsideInst env n us args=INR(ni,s)` THEN
  ASM_REWRITE_TAC[SOURCE_TARGET_OUTSIDE_INST;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN] THEN
  DISCH_THEN(X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC) THEN
  (fun ((asl,w)as goal)->
    let th=List.find(fun th->can(find_term(fun t->try fst(dest_const(fst(strip_comb t)))="source_piBinders" with Failure _->false))(concl th))(List.map snd asl) in
    UNDISCH_TAC(concl th)goal) THEN
  MP_TAC(ISPEC `source_piBinders ty` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `bs:kexpr list`(X_CHOOSE_THEN `body:kexpr` ASSUME_TAC)) THEN
  MP_TAC(ISPEC `body:kexpr`(cases "kexpr")) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN(REPEAT_TCL CHOOSE_THEN ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[SOURCE_FAIL;distinctness "sum";injectivity "sum";PAIR_EQ] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC[`ty:kexpr`;`bs:kexpr list`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_STORED_OUTSIDE_INDEX_ARITY = prove
 (`!D env m n cv caps us args ni s.
   source_lfpFormerEntry D env m n cv caps /\ LENGTH args=LENGTH(source_lfpParams D) /\
   source_targetOutsideInst env n us args=INR(ni,s) ==> ni=LENGTH(source_lfpIndices D m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_FORMER_ENTRY] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`env:kenv`;`n:kname`;`us:klevel list`;`args:kexpr list`;`cv:constant_val`;`caps:ind_caps`;`ni:num`;`s:klevel`]
   SOURCE_TARGET_OUTSIDE_INSTANCE_PARTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `bs:kexpr list` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL[`args:kexpr list`;`MAP(source_instantiateLevels(cv_lparams cv)us)(source_lfpOwnParams D m)`;
   `MAP(source_instantiateLevels(cv_lparams cv)us)(source_lfpIndices D m)`;
   `uc_subst(cv_lparams cv)us(source_formerSort cv)`;`ty:kexpr`]SOURCE_SPECIALIZED_SORT_ARITY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_MAP] THEN
    MP_TAC(ASSUME `source_instPisWith args(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME ty`) THEN
    ONCE_REWRITE_TAC[GSYM(ASSUME `source_mkPis(source_lfpOwnParams D m)(source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv)))=cv_type cv`)] THEN
    ASM_REWRITE_TAC[SOURCE_LEVELS_MK_PIS;SOURCE_INSTANTIATELEVELS];
    ASM_REWRITE_TAC[FST;LENGTH_MAP]]);;
let source_generator_outside_arity_theorems=[
 "SOURCE_TARGET_OUTSIDE_INSTANCE_PARTS",SOURCE_TARGET_OUTSIDE_INSTANCE_PARTS;
 "SOURCE_STORED_OUTSIDE_INDEX_ARITY",SOURCE_STORED_OUTSIDE_INDEX_ARITY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATOR OUTSIDE ARITY VERIFIED] %s\n%!" name)source_generator_outside_arity_theorems;;
