(* SimC.lean's key-backed invariant. Each memo entry has its own fuel
   witness, uniformly over well-scoped depths. No common fuel is selected. *)
open Con_leche;;
open Source_cached_control;;
open Source_knot;;
open Source_inference;;
open Source_lambda;;
open Source_syntax;;
open Source_iota;;
open Source_list_inst;;
open Level_compare;;
open Level_zeroness;;
let SOURCE_CACHED_MODE_OK = new_recursive_definition source_mode_memos_RECURSION
 `!mode env wc cheap wh infer io eq.
  source_cachedModeOK mode env(SourceModeMemos wc cheap wh infer io eq) <=>
   (!k v. wc k=SOME v ==> ?fuel. !d. source_wscoped d k ==>
     source_call_whnfcore(source_pureKnot mode fuel)F env d k=INR v) /\
   (!k v. cheap k=SOME v ==> ?fuel. !d. source_wscoped d k ==>
     source_call_whnfcore(source_pureKnot mode fuel)T env d k=INR v) /\
   (!k v. wh k=SOME v ==> ?fuel. !d. source_wscoped d k ==>
     source_call_whnf(source_pureKnot mode fuel)env d k=INR v) /\
   (!k v. infer k=SOME v ==> ?fuel. !d. source_wscoped d k ==>
     source_call_infer(source_pureKnot mode fuel)env d k=INR v) /\
   (!k v. io k=SOME v ==> ?fuel. !d. source_wscoped d k ==>
     source_call_inferio(source_pureKnot mode fuel)env d k=INR v) /\
   (!a b value. eq(a,b)=SOME value ==> ?fuel. !d.
     source_wscoped d a /\ source_wscoped d b ==>
     source_call_defeq(source_pureKnot mode fuel)env d a b=INR value)`;;
let SOURCE_CACHED_RESIDUE = new_definition
 `source_cachedResidue st <=>
   (!u v. source_cachedSimp st u=SOME v ==> v=uc_simplify u) /\
   (!u b. source_cachedNonzero st u=SOME b ==> b=uc_nonzero u) /\
   (!l r b. source_cachedEquiv st(l,r)=SOME b ==> uc_equiv l r=SOME b)`;;
let SOURCE_CACHED_OK = new_definition
 `source_cachedOK mode env st <=>
   (!n us value. source_cachedTypes st(n,us)=SOME value ==> ?ci.
     Env_find env n=SOME ci /\
     value=source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci))) /\
   (!n us value. source_cachedValues st(n,us)=SOME value ==> ?cv body hint.
     Env_find env n=SOME(CIDefn cv body hint) /\
     value=source_instantiateLevels(cv_lparams cv)us body) /\
   (!c j us value. source_cachedRules st(c,j,us)=SOME value ==> ?cv mi rp rules rl.
     Env_find env c=SOME(CIRec cv mi rp rules) /\ source_findRecRule rules j=SOME rl /\
     value=source_instantiateLevels(cv_lparams cv)us(rr_rhs rl)) /\
   source_cachedModeOK mode env(source_cachedActive st) /\
   source_cachedResidue st /\
   (!k vs d value. source_cachedInst st(k,vs,d)=SOME value ==>
     value=source_instantiateList vs k d) /\
   source_cachedModeOK(source_toEager mode)env(source_cachedEager st)`;;
let SOURCE_CACHED_MODE_EMPTY_OK = prove
 (`!mode env. source_cachedModeOK mode env source_modeMemosEmpty`,
  REWRITE_TAC[SOURCE_MODE_MEMOS_EMPTY;SOURCE_CACHED_MODE_OK;distinctness "option"]);;
let SOURCE_CACHED_OK_RESIDUE = prove
 (`!mode env st. source_cachedOK mode env st ==> source_cachedResidue st`,
  SIMP_TAC[SOURCE_CACHED_OK]);;
let SOURCE_CACHED_EMPTY_RESIDUE = prove
 (`source_cachedResidue source_cachedEmpty`,
  REWRITE_TAC[SOURCE_CACHED_RESIDUE;SOURCE_CACHED_EMPTY;SOURCE_CACHED_SIMP;
    SOURCE_CACHED_NONZERO;SOURCE_CACHED_EQUIV;distinctness "option"]);;
let SOURCE_CACHED_FLUSH_RESIDUE = prove
 (`!st. source_cachedResidue st ==> source_cachedResidue(source_cachedFlushed st)`,
  REWRITE_TAC[SOURCE_CACHED_RESIDUE;SOURCE_CACHED_FLUSH_LEVELS]);;
let SOURCE_CACHED_FLUSH_OK = prove
 (`!mode env st. source_cachedResidue st ==>
   source_cachedOK mode env(source_cachedFlushed st)`,
  REWRITE_TAC[SOURCE_CACHED_OK;SOURCE_CACHED_FLUSH_ENV_MEMOS;
    SOURCE_CACHED_MODE_EMPTY_OK;distinctness "option"] THEN
  MESON_TAC[SOURCE_CACHED_FLUSH_RESIDUE]);;
let SOURCE_CACHED_EMPTY_OK = prove
 (`!mode env. source_cachedOK mode env source_cachedEmpty`,
  SUBGOAL_THEN `source_cachedFlushed source_cachedEmpty=source_cachedEmpty` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_CACHED_EMPTY;SOURCE_CACHED_FLUSHED];
    ASM_MESON_TAC[SOURCE_CACHED_FLUSH_OK;SOURCE_CACHED_EMPTY_RESIDUE]]);;
let SOURCE_CACHED_FLUSH_RUN_OK = prove
 (`!mode env st value next. source_cachedResidue st /\
   source_cachedFlush st=INR(value,next) ==>
   value=T /\ next=source_cachedFlushed st /\ source_cachedOK mode env next`,
  REWRITE_TAC[SOURCE_CACHED_FLUSH_RUN;injectivity "sum";PAIR_EQ] THEN
  MESON_TAC[SOURCE_CACHED_FLUSH_OK]);;
let source_cached_invariant_theorems=[
 "SOURCE_CACHED_MODE_EMPTY_OK",SOURCE_CACHED_MODE_EMPTY_OK;
 "SOURCE_CACHED_OK_RESIDUE",SOURCE_CACHED_OK_RESIDUE;
 "SOURCE_CACHED_EMPTY_RESIDUE",SOURCE_CACHED_EMPTY_RESIDUE;
 "SOURCE_CACHED_FLUSH_RESIDUE",SOURCE_CACHED_FLUSH_RESIDUE;
 "SOURCE_CACHED_FLUSH_OK",SOURCE_CACHED_FLUSH_OK;
 "SOURCE_CACHED_EMPTY_OK",SOURCE_CACHED_EMPTY_OK;
 "SOURCE_CACHED_FLUSH_RUN_OK",SOURCE_CACHED_FLUSH_RUN_OK];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED INVARIANT VERIFIED] %s\n%!" name)source_cached_invariant_theorems;;
