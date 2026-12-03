(* The two memo towers remain separate across the actual eager swap.
   A cached IO inference entry is never promoted to full inference. *)
open Con_leche;;
open Source_cached_control;;
open Source_cached_invariant;;
open Source_lambda;;
let SOURCE_CACHED_ENTER_EAGER_OK = prove
 (`!mode env st. source_cachedOK mode env st ==>
   source_cachedOK(source_toEager mode)env
    (SND(source_cachedEnterEager(source_eagerMode mode)st))`,
  MATCH_MP_TAC source_mode_INDUCT THEN REPEAT CONJ_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC source_cached_state_INDUCT THEN
  REWRITE_TAC[SOURCE_EAGER_MODE;SOURCE_TO_EAGER;SOURCE_CACHED_ENTER_EAGER;SND;
    SOURCE_CACHED_OK;SOURCE_CACHED_TYPES;SOURCE_CACHED_VALUES;SOURCE_CACHED_RULES;
    SOURCE_CACHED_ACTIVE;SOURCE_CACHED_EAGER;SOURCE_CACHED_INST;SOURCE_CACHED_RESIDUE;
    SOURCE_CACHED_SIMP;SOURCE_CACHED_NONZERO;SOURCE_CACHED_EQUIV;SOURCE_CACHED_MODE_EMPTY_OK] THEN
  MESON_TAC[]);;
let SOURCE_CACHED_EAGER_SAVED_OK = prove
 (`!mode env st plain. source_cachedOK mode env st /\
   FST(source_cachedEnterEager(source_eagerMode mode)st)=SOME plain ==>
   source_cachedModeOK mode env plain`,
  MATCH_MP_TAC source_mode_INDUCT THEN REPEAT CONJ_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC source_cached_state_INDUCT THEN
  REWRITE_TAC[SOURCE_EAGER_MODE;SOURCE_CACHED_ENTER_EAGER;FST;distinctness "option";
    injectivity "option";SOURCE_CACHED_OK;SOURCE_CACHED_ACTIVE] THEN MESON_TAC[]);;
let SOURCE_CACHED_LEAVE_EAGER_OK = prove
 (`!mode env st next. source_cachedOK mode env st /\
   source_cachedOK(source_toEager mode)env next ==>
   source_cachedOK mode env
    (source_cachedLeaveEager next(FST(source_cachedEnterEager(source_eagerMode mode)st)))`,
  MATCH_MP_TAC source_mode_INDUCT THEN REPEAT CONJ_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC source_cached_state_INDUCT THEN REPEAT GEN_TAC THEN
  SPEC_TAC(`next:source_cached_state`,`next:source_cached_state`) THEN
  MATCH_MP_TAC source_cached_state_INDUCT THEN
  REWRITE_TAC[SOURCE_EAGER_MODE;SOURCE_TO_EAGER;SOURCE_CACHED_ENTER_EAGER;FST;
    SOURCE_CACHED_LEAVE_EAGER;SOURCE_CACHED_OK;SOURCE_CACHED_TYPES;SOURCE_CACHED_VALUES;
    SOURCE_CACHED_RULES;SOURCE_CACHED_ACTIVE;SOURCE_CACHED_EAGER;SOURCE_CACHED_INST;
    SOURCE_CACHED_RESIDUE;SOURCE_CACHED_SIMP;SOURCE_CACHED_NONZERO;SOURCE_CACHED_EQUIV] THEN
  MESON_TAC[]);;
let SOURCE_CACHED_WITH_EAGER_PRESERVES = prove
 (`!mode env body st value next.
   source_cachedOK mode env st /\
   (!entered v out. source_cachedOK(source_toEager mode)env entered /\
      body entered=INR(v,out) ==> source_cachedOK(source_toEager mode)env out) /\
   source_cachedWithEager mode body st=INR(value,next) ==>
   source_cachedOK mode env next`,
  REWRITE_TAC[SOURCE_CACHED_WITH_EAGER_RUN] THEN
  MESON_TAC[SOURCE_CACHED_ENTER_EAGER_OK;SOURCE_CACHED_LEAVE_EAGER_OK]);;
let source_cached_eager_invariant_theorems=[
 "SOURCE_CACHED_ENTER_EAGER_OK",SOURCE_CACHED_ENTER_EAGER_OK;
 "SOURCE_CACHED_EAGER_SAVED_OK",SOURCE_CACHED_EAGER_SAVED_OK;
 "SOURCE_CACHED_LEAVE_EAGER_OK",SOURCE_CACHED_LEAVE_EAGER_OK;
 "SOURCE_CACHED_WITH_EAGER_PRESERVES",SOURCE_CACHED_WITH_EAGER_PRESERVES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED EAGER INVARIANT VERIFIED] %s\n%!" name)source_cached_eager_invariant_theorems;;
