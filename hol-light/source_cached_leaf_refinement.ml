(* Concrete cached leaves and stored-definition unfolding. These results
   consume the actual cache/index read and preserve its state writes.
   No body-simulation or declaration-soundness premise occurs here. *)
open Con_leche;;
open Source_inference;;
open Source_cached_calls;;
open Source_cached_inference_operations;;
open Source_cached_inference_body;;
open Source_cached_constant_reads;;
open Source_cached_constant_effects;;
open Source_cached_invariant;;
open Source_indexed_env;;
open Source_indexed_literal_guards;;
open Source_delta;;
open Source_knot;;
open Source_fuel_run_composition;;
let SOURCE_CACHED_UNFOLD_DEFINITION = new_definition
 `source_cachedUnfoldDefinition fe e=match getAppFn e with
   EConst n us -> (match source_indexedFind fe n with
    SOME(CIDefn cv body hint) ->
     if LENGTH us=LENGTH(cv_lparams cv) then
      source_cachedBind(source_cachedValueAt fe n n us)(\value.
       source_cachedPure(SOME(mkAppN value(getAppArgs e))))
     else source_cachedPure NONE
   | _ -> source_cachedPure NONE)
  | _ -> source_cachedPure NONE`;;
let SOURCE_CACHED_INFER_CONST_CORRECT = prove
 (`!mode env fe r d n us st value next.
   source_cachedOK mode env st /\ (!name. source_indexedFind fe name=Env_find env name) /\
   source_cachedInferBody r fe d(EConst n us)st=INR(value,next) ==>
   source_cachedOK mode env next /\
   (!full pure. source_inferBody full pure env d(EConst n us)=INR value) /\
   source_call_infer(source_pureKnot mode 1)env d(EConst n us)=INR value /\
   source_call_inferio(source_pureKnot mode 1)env d(EConst n us)=INR value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:source_cached_calls`;`fe:source_indexed_env`;`d:num`;`n:kname`;
    `us:klevel list`;`st:source_cached_state`;`value:kexpr`;`next:source_cached_state`]
    SOURCE_CACHED_INFER_CONST_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ci:constant_info` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `Env_find env n=SOME ci` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(ISPECL [`mode:source_mode`;`env:kenv`;`fe:source_indexed_env`;`n:kname`;`n:kname`;
    `us:klevel list`;`st:source_cached_state`;`value:kexpr`;`next:source_cached_state`]
    SOURCE_CACHED_TYPE_AT_CORRECT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `ci':constant_info` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ci':constant_info=ci` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_INFER_BODY;SOURCE_BIND_INR;SOURCE_GUARD;
   ARITH_RULE `1=SUC 0`;SOURCE_KNOT_INFER_SLOT;SOURCE_KNOT_IO_SLOT;
   SOURCE_INFER_FULL_BODY;SOURCE_INFER_ONLY_BODY]);;
let SOURCE_CACHED_INFER_FVAR_CORRECT = prove
 (`!mode env fe r d i ty st value next.
   source_cachedOK mode env st /\
   source_cachedInferBody r fe d(EFVar i ty)st=INR(value,next) ==>
   source_cachedOK mode env next /\ next=st /\ value=ty /\ i<d /\
   source_call_infer(source_pureKnot mode 1)env d(EFVar i ty)=INR value /\
   source_call_inferio(source_pureKnot mode 1)env d(EFVar i ty)=INR value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_INFER_BODY] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_CACHED_THROW;distinctness "sum"] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ARITH_RULE `1=SUC 0`;SOURCE_KNOT_INFER_SLOT;SOURCE_KNOT_IO_SLOT;
   SOURCE_INFER_FULL_BODY;SOURCE_INFER_ONLY_BODY;SOURCE_INFER_BODY]);;
let SOURCE_CACHED_INFER_LITERAL_CORRECT = prove
 (`!l mode env fe r d st value next.
   source_cachedOK mode env st /\ (!name. source_indexedFind fe name=Env_find env name) /\
   source_cachedInferBody r fe d(ELit l)st=INR(value,next) ==>
   source_cachedOK mode env next /\ next=st /\
   source_call_infer(source_pureKnot mode 1)env d(ELit l)=INR value /\
   source_call_inferio(source_pureKnot mode 1)env d(ELit l)=INR value`,
  MATCH_MP_TAC literal_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CACHED_INFER_BODY] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_CACHED_THROW;distinctness "sum"] THEN
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[ARITH_RULE `1=SUC 0`;SOURCE_KNOT_INFER_SLOT;SOURCE_KNOT_IO_SLOT;
   SOURCE_INFER_FULL_BODY;SOURCE_INFER_ONLY_BODY;SOURCE_INFER_BODY] THEN
  ASM_MESON_TAC[SOURCE_INDEXED_NAT_SUPPORTED_EQ;SOURCE_INDEXED_STR_SUPPORTED_EQ]);;
let SOURCE_CACHED_PROJECTION_RUN = prove
 (`!fe sn i pe te st value next.
   source_cachedInferProjection fe sn i pe te st=INR(value,next) ==>
   next=st /\ ?cn us entry. getAppFn te=EConst cn us /\
    source_indexedFindProj fe cn i=SOME entry /\ cn=sn /\
    LENGTH(getAppArgs te)=source_pe_numparams entry /\
    LENGTH us=LENGTH(source_pe_levelparams entry) /\ source_entryFireOk entry us /\
    value=source_typeAt entry us(getAppArgs te)pe`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_INFER_PROJECTION] THEN
  MP_TAC(ISPEC `getAppFn te` (cases "kexpr")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_THROW;distinctness "sum"] THEN
  (fun ((asl,w)as g)->
   let term=find_term(fun t->try let f,_=strip_comb t in fst(dest_const f)="source_indexedFindProj" with _->false)w in
   STRUCT_CASES_THEN (fun th -> ASSUME_TAC th THEN SUBST1_TAC th) (ISPEC term(cases "option"))g) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_THROW;distinctness "sum";SOURCE_CACHED_BIND_RUN;
   SOURCE_CACHED_REQUIRE_RUN;SOURCE_CACHED_PURE_RUN] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_CACHED_THROW;distinctness "sum";
   SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_REQUIRE_RUN;SOURCE_CACHED_PURE_RUN] THEN ASM_MESON_TAC[]);;
let SOURCE_CACHED_PROJECTION_CORRECT = prove
 (`!mode env fe sn i pe te st value next.
   source_cachedOK mode env st /\ (!cn field. source_indexedFindProj fe cn field=Env_findProj env cn field) /\
   source_cachedInferProjection fe sn i pe te st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_inferProjection env sn i pe te=INR value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`fe:source_indexed_env`;`sn:kname`;`i:num`;`pe:kexpr`;`te:kexpr`;
    `st:source_cached_state`;`value:kexpr`;`next:source_cached_state`] SOURCE_CACHED_PROJECTION_RUN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_THEN `cn:kname=sn` SUBST_ALL_TAC THEN
  ASM_REWRITE_TAC[SOURCE_INFER_PROJECTION;SOURCE_GUARD;SOURCE_BIND_INR]);;
let SOURCE_CACHED_UNFOLD_RUN = prove
 (`!mode env fe e st value next.
   source_cachedOK mode env st /\ (!name. source_indexedFind fe name=Env_find env name) /\
   source_cachedUnfoldDefinition fe e st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_unfoldDefinition env e=value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_cachedUnfoldDefinition fe e st=INR(value,next)` THEN
  REWRITE_TAC[SOURCE_CACHED_UNFOLD_DEFINITION;SOURCE_UNFOLD_DEFINITION;SOURCE_UNFOLD_HEAD] THEN
  MP_TAC(ISPEC `getAppFn e`(cases "kexpr")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_UNFOLD_HEAD] THEN
  TRY(STRIP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  (fun ((asl,w)as g)->
   let term=find_term(fun t->try let f,_=strip_comb t in fst(dest_const f)="Env_find" with _->false)w in
   STRUCT_CASES_THEN (fun th -> ASSUME_TAC th THEN SUBST1_TAC th) (ISPEC term(cases "option"))g) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_UNFOLD_FOUND] THEN
  TRY(STRIP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  (fun ((asl,w)as g)->
   let ci=find_term(fun t->is_var t && type_of t=`:constant_info`)w in
   STRUCT_CASES_THEN SUBST_ALL_TAC (ISPEC ci(cases "constant_info"))g) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_UNFOLD_INFO] THEN
  TRY(STRIP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_CACHED_BIND_RUN] THEN
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun read -> MP_TAC(MATCH_MP SOURCE_CACHED_VALUE_AT_CORRECT
    (CONJ (ASSUME `source_cachedOK mode env st`)
      (CONJ (ASSUME `!name. source_indexedFind fe name=Env_find env name`) read)))) THEN
  ASM_REWRITE_TAC[injectivity "option";injectivity "constant_info"] THEN
  MESON_TAC[]);;
let source_cached_leaf_refinement_theorems=[
 "SOURCE_CACHED_INFER_CONST_CORRECT",SOURCE_CACHED_INFER_CONST_CORRECT;
 "SOURCE_CACHED_INFER_FVAR_CORRECT",SOURCE_CACHED_INFER_FVAR_CORRECT;
 "SOURCE_CACHED_INFER_LITERAL_CORRECT",SOURCE_CACHED_INFER_LITERAL_CORRECT;
 "SOURCE_CACHED_PROJECTION_RUN",SOURCE_CACHED_PROJECTION_RUN;
 "SOURCE_CACHED_PROJECTION_CORRECT",SOURCE_CACHED_PROJECTION_CORRECT;
 "SOURCE_CACHED_UNFOLD_RUN",SOURCE_CACHED_UNFOLD_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED LEAF REFINEMENT VERIFIED] %s\n%!" name)source_cached_leaf_refinement_theorems;;
