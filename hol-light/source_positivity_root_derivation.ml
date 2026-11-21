(* The real root constructor traversal produces finite forests with no
   assumed callback property, using the completed fueled walk induction. *)
open Con_leche;;
open Source_nest_root;;
open Source_positivity_derivation;;
open Source_positivity_cache;;
open Source_positivity_ctor_derivation;;
open Source_positivity_fuel_derivation;;
open Source_constructor_key_support;;
open Source_nest_key_invariant;;
let SOURCE_POS_CHECKED_CTORS_DERIVATION = prove
 (`!cs r env ctx prog hi us ds names holes st out.
   source_keysAll(source_posCachedFrame r env ctx)st /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(source_whnfWalkFuel crest))
    prog hi us ds names holes cs st=INR out ==>
   source_keysAll(source_posCachedFrame r env ctx)(SND out) /\
   ?ts. source_posDeriv r env ctx(SourcePosCtors prog hi us ds names holes cs)ts`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`cs:(constant_val#num)list`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
   `source_keysAll(source_posCachedFrame r env ctx)`;
   `\crest:kexpr. source_nestPos r env ctx(source_whnfWalkFuel crest)`;
   `prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;
   `st:source_nest_state`;`out:(source_nest_kind list#kexpr)list#source_nest_state`]SOURCE_POS_CTORS_RUN_DERIVATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
    [REWRITE_TAC[SOURCE_KEYS_ALL] THEN MESON_TAC[];
     MESON_TAC[SOURCE_POS_FUEL_RUN_DERIVATION]];REWRITE_TAC[]]);;
let SOURCE_POS_ROOT_RUN_DERIVATION = prove
 (`!css r env ctx holes st out.
   source_keysAll(source_posCachedFrame r env ctx)st /\ source_nestRoot r env ctx holes css st=INR out ==>
   source_keysAll(source_posCachedFrame r env ctx)(SND out) /\
   ?forests. ALL2(\cs ts. source_posDeriv r env ctx
     (SourcePosCtors[](source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes cs)ts)css forests`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_ROOT;injectivity "sum"] THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_MESON_TAC[SND];EXISTS_TAC `[]:(source_pos_tree list)list` THEN REWRITE_TAC[ALL2]];ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "root_induction") THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_NEST_ROOT;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`h:(constant_val#num)list`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
   `[]:source_nest_hole list`;`source_hiAt ctx 0`;`MAP LParam(source_ctxLps ctx)`;`source_ctxParams ctx`;
   `source_ctxNames ctx`;`holes:kexpr list`;`st:source_nest_state`;
   `x:(source_nest_kind list#kexpr)list#source_nest_state`]SOURCE_POS_CHECKED_CTORS_DERIVATION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_TAC `ts:source_pos_tree list`)) THEN
  REMOVE_THEN "root_induction"(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`holes:kexpr list`;
   `SND(x:(source_nest_kind list#kexpr)list#source_nest_state)`;
   `x':((source_nest_kind list#kexpr)list)list#source_nest_state`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_TAC `forests:(source_pos_tree list)list`)) THEN
  CONJ_TAC THENL [ASM_MESON_TAC[SND];
    EXISTS_TAC `CONS(ts:source_pos_tree list)forests` THEN ASM_REWRITE_TAC[ALL2]]);;
let SOURCE_POS_EMPTY_ROOT_DERIVATION = prove
 (`!r env ctx holes css out.
   source_nestRoot r env ctx holes css source_emptyNestState=INR out ==>
   source_keysAll(source_posCachedFrame r env ctx)(SND out) /\
   ?forests. ALL2(\cs ts. source_posDeriv r env ctx
    (SourcePosCtors[](source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes cs)ts)css forests`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_POS_ROOT_RUN_DERIVATION THEN
  EXISTS_TAC `source_emptyNestState` THEN ASM_REWRITE_TAC[SOURCE_KEYS_ALL_EMPTY]);;
let source_positivity_root_derivation_theorems=[
 "SOURCE_POS_CHECKED_CTORS_DERIVATION",SOURCE_POS_CHECKED_CTORS_DERIVATION;
 "SOURCE_POS_ROOT_RUN_DERIVATION",SOURCE_POS_ROOT_RUN_DERIVATION;
 "SOURCE_POS_EMPTY_ROOT_DERIVATION",SOURCE_POS_EMPTY_ROOT_DERIVATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY ROOT DERIVATION VERIFIED] %s\n%!" name)source_positivity_root_derivation_theorems;;
