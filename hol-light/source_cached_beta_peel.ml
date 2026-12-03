(* Literal betaPeelI control and persistent instListM effects. The pure
   expression mirror records the term handed back to the outer loop;
   identifying that loop with the original chained core is separate. *)
open Con_leche;;
open Source_inference;;
open Source_cached_calls;;
open Source_cached_instantiation_cache;;
open Source_cached_invariant;;
open Source_list_inst;;
let source_cached_whnf_step_INDUCT,source_cached_whnf_step_RECURSION = define_type
 "source_cached_whnf_step = SourceCachedWhnfDone kexpr | SourceCachedWhnfContinue kexpr";;
let SOURCE_BETA_PEEL_TERM = new_recursive_definition list_RECURSION
 `(!t acc.source_betaPeelTerm [] t acc=source_instantiateList acc t 0) /\
  (!a rest t acc.source_betaPeelTerm(CONS a rest)t acc=
    match t with ELam ty body->source_betaPeelTerm rest body(CONS a acc)
     | _->mkAppN(source_instantiateList acc t 0)(CONS a rest))`;;
let SOURCE_CACHED_BETA_PEEL = new_recursive_definition list_RECURSION
 `(!t acc.source_cachedBetaPeel [] t acc=
    source_cachedBind(source_cachedInstList t acc 0)(\opened.source_cachedPure(SourceCachedWhnfContinue opened))) /\
  (!a rest t acc.source_cachedBetaPeel(CONS a rest)t acc=
    match t with ELam ty body->source_cachedBetaPeel rest body(CONS a acc)
     | _->source_cachedBind(source_cachedInstList t acc 0)
      (\opened.source_cachedPure(SourceCachedWhnfContinue(mkAppN opened(CONS a rest)))))`;;
let SOURCE_CACHED_BETA_PEEL_SUCCESS = prove
 (`!args mode env t acc st.source_cachedOK mode env st ==>
   ?next.source_cachedBetaPeel args t acc st=INR(SourceCachedWhnfContinue(source_betaPeelTerm args t acc),next) /\
    source_cachedOK mode env next`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`mode:source_mode`;`env:kenv`;`st:source_cached_state`;`t:kexpr`;`acc:kexpr list`;`0`]
      SOURCE_CACHED_INST_LIST_SUCCESS) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `next:source_cached_state` STRIP_ASSUME_TAC) THEN EXISTS_TAC `next:source_cached_state` THEN
    ASM_REWRITE_TAC[SOURCE_CACHED_BETA_PEEL;SOURCE_BETA_PEEL_TERM;SOURCE_CACHED_BIND;
      SOURCE_BIND_INR;FST;SND;SOURCE_CACHED_PURE];
    REPEAT GEN_TAC THEN DISCH_TAC THEN STRUCT_CASES_TAC(ISPEC `t:kexpr`(cases "kexpr")) THEN
    REWRITE_TAC[SOURCE_CACHED_BETA_PEEL;SOURCE_BETA_PEEL_TERM] THEN
    TRY(ASM_MESON_TAC[]) THEN
    ASM_MESON_TAC[SOURCE_CACHED_INST_LIST_SUCCESS;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN]]);;
let SOURCE_CACHED_BETA_PEEL_EXACT = prove
 (`!args mode env t acc st step next.source_cachedOK mode env st /\
   source_cachedBetaPeel args t acc st=INR(step,next) ==>
   step=SourceCachedWhnfContinue(source_betaPeelTerm args t acc) /\ source_cachedOK mode env next`,
  MESON_TAC[SOURCE_CACHED_BETA_PEEL_SUCCESS;injectivity "sum";PAIR_EQ]);;
let SOURCE_CACHED_BETA_PEEL_FINITE_CAPACITY = prove
 (`!args t acc st step next.FINITE(source_instMemoDomain(source_cachedInst st)) /\
   source_cachedInstSize st<=source_cachedInstCap /\ source_cachedBetaPeel args t acc st=INR(step,next) ==>
   FINITE(source_instMemoDomain(source_cachedInst next)) /\ source_cachedInstSize next<=source_cachedInstCap`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CACHED_BETA_PEEL;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN] THEN
    MESON_TAC[SOURCE_CACHED_INST_LIST_FINITE;SOURCE_CACHED_INST_LIST_CAPACITY];
    REPEAT GEN_TAC THEN STRIP_TAC THEN STRUCT_CASES_TAC(ISPEC `t:kexpr`(cases "kexpr")) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_BETA_PEEL;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN]) THEN
    ASM_MESON_TAC[SOURCE_CACHED_INST_LIST_FINITE;SOURCE_CACHED_INST_LIST_CAPACITY]]);;
let source_cached_beta_peel_theorems=[
 "SOURCE_CACHED_BETA_PEEL_SUCCESS",SOURCE_CACHED_BETA_PEEL_SUCCESS;
 "SOURCE_CACHED_BETA_PEEL_EXACT",SOURCE_CACHED_BETA_PEEL_EXACT;
 "SOURCE_CACHED_BETA_PEEL_FINITE_CAPACITY",SOURCE_CACHED_BETA_PEEL_FINITE_CAPACITY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED BETA PEEL VERIFIED] %s\n%!" name)source_cached_beta_peel_theorems;;
