(* Structural StateT execution algebra for the concrete dynamic bodies.
   Relations below are operational code builders, not predicates tested by
   a checker. Local refinement hypotheses are used only by composition
   lemmas and must be discharged by the concrete body/fuel induction. *)
open Con_leche;;
open Source_actual_promise_protocol;;
open Source_actual_promise_force;;
open Source_actual_promise_index_reads;;
open Source_actual_promise_cached_reads;;
open Source_cached_calls;;
open Source_cached_control;;
open Source_cached_memo_lanes;;
open Source_cached_memo_wrappers;;
open Source_cached_constant_reads;;
open Source_inference;;
let SOURCE_PROMISE_LIFT = new_definition
 `source_promiseLift(f:source_cached_state->source_error+(A#source_cached_state))st
   (before:source_force_state)(commands:source_force_command list)result after <=>
   commands=[] /\ after=before /\ result=f st`;;
let SOURCE_PROMISE_BIND = new_definition
 `source_promiseBind
   (first:source_cached_state->source_force_state->source_force_command list->
      (source_error+(A#source_cached_state))->source_force_state->bool)
   (next:A->source_cached_state->source_force_state->source_force_command list->
      (source_error+(B#source_cached_state))->source_force_state->bool)
   st before commands result after <=>
   (?err.first st before commands(INL err)after /\ result=INL err) \/
   (?head tail value cache middle.first st before head(INR(value,cache))middle /\
     next value cache middle tail result after /\ commands=APPEND head tail)`;;
let SOURCE_PROMISE_REFINES = new_definition
 `source_promiseRefines size sync
   (run:source_cached_state->source_force_state->source_force_command list->
     (source_error+(A#source_cached_state))->source_force_state->bool)
   (pure:(constant_info list#source_proj_table list)list->source_cached_state->source_error+(A#source_cached_state)) <=>
   !st before commands result after.source_forceGood before /\ run st before commands result after ==>
    source_forceRun size sync commands before after /\
    !rest final.source_forceRun size sync rest after final ==>
     pure(source_promiseSnapshot size(source_forcePromises final))st=result`;;
let SOURCE_PROMISE_LIFT_REFINES = prove
 (`!size sync(f:source_cached_state->source_error+(A#source_cached_state)).
   source_promiseRefines size sync(source_promiseLift f)(\slots.f)`,
  REWRITE_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_LIFT;SOURCE_FORCE_RUN] THEN MESON_TAC[]);;
let SOURCE_PROMISE_BIND_REFINES = prove
 (`!size sync first next pure tail.
   source_promiseRefines size sync first pure /\
   (!value:A.source_promiseRefines size sync(next value)(tail value)) ==>
   source_promiseRefines size sync(source_promiseBind first next)
    (\slots.source_cachedBind(pure slots)(\value.tail value slots))`,
  REWRITE_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_BIND] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
  ASM_MESON_TAC[SOURCE_FORCE_RUN_APPEND;SOURCE_FORCE_RUN_GOOD;SOURCE_CACHED_BIND;
    SOURCE_BIND_INL;SOURCE_BIND_INR;FST;SND]);;
let SOURCE_PROMISE_TYPE_REFINES = prove
 (`!size sync actor fe interned name us.
   source_promiseRefines size sync(source_promiseTypeRun fe size sync actor name us)
    (\slots.source_cachedTypeAt(source_promiseIndex fe slots)interned name us)`,
  REWRITE_TAC[SOURCE_PROMISE_REFINES] THEN
  MESON_TAC[SOURCE_PROMISE_TYPE_RUN_PROGRESS;SOURCE_PROMISE_TYPE_FINAL]);;
let SOURCE_PROMISE_VALUE_REFINES = prove
 (`!size sync actor fe interned name us.
   source_promiseRefines size sync(source_promiseValueRun fe size sync actor name us)
    (\slots.source_cachedValueAt(source_promiseIndex fe slots)interned name us)`,
  REWRITE_TAC[SOURCE_PROMISE_REFINES] THEN
  MESON_TAC[SOURCE_PROMISE_VALUE_RUN_PROGRESS;SOURCE_PROMISE_VALUE_FINAL]);;
let SOURCE_PROMISE_RULE_REFINES = prove
 (`!size sync actor fe internedC internedJ c j us.
   source_promiseRefines size sync(source_promiseRuleRun fe size sync actor c j us)
    (\slots.source_cachedRuleAt(source_promiseIndex fe slots)internedC internedJ c j us)`,
  REWRITE_TAC[SOURCE_PROMISE_REFINES] THEN
  MESON_TAC[SOURCE_PROMISE_RULE_RUN_PROGRESS;SOURCE_PROMISE_RULE_FINAL]);;
let SOURCE_PROMISE_MEMO_UNARY = new_definition
 `source_promiseMemoUnary lane body d e st before commands result after <=>
   (match source_modeUnary lane(source_cachedActive st)e with
     SOME value -> source_promiseLift(source_cachedPure value)st before commands result after
    | NONE -> source_promiseBind(body d e)
      (\value.source_promiseLift(\cache.INR(value,source_cachedSetActive
       (source_modeStoreUnary lane e value(source_cachedActive cache))cache)))
      st before commands result after)`;;
let SOURCE_PROMISE_MEMO_BINARY = new_definition
 `source_promiseMemoBinary body d a b st before commands result after <=>
   (match source_modeBinary(source_cachedActive st)(a,b) with
     SOME value -> source_promiseLift(source_cachedPure value)st before commands result after
    | NONE -> source_promiseBind(body d a b)
      (\value.source_promiseLift(\cache.INR(value,source_cachedSetActive
       (source_modeStoreBinary a b value(source_cachedActive cache))cache)))
      st before commands result after)`;;
let SOURCE_PROMISE_MEMO_UNARY_REFINES = prove
 (`!size sync lane body pure d e.
   source_promiseRefines size sync(body d e)(\slots.pure slots d e) ==>
   source_promiseRefines size sync(source_promiseMemoUnary lane body d e)
    (\slots.source_cachedMemoUnary lane(pure slots)d e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_REFINES] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_MEMO_UNARY;SOURCE_CACHED_MEMO_UNARY] THEN
  STRUCT_CASES_TAC(ISPEC `source_modeUnary lane(source_cachedActive st)e`(cases "option")) THEN
  REWRITE_TAC[SOURCE_PROMISE_BIND;SOURCE_PROMISE_LIFT;SOURCE_CACHED_PURE;SOURCE_FORCE_RUN] THEN
  STRIP_TAC THEN REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
  ASM_MESON_TAC[SOURCE_FORCE_RUN_GOOD;SOURCE_FORCE_RUN_APPEND;SOURCE_FORCE_RUN;
   SOURCE_BIND_INL;SOURCE_BIND_INR;FST;SND]);;
let SOURCE_PROMISE_MEMO_BINARY_REFINES = prove
 (`!size sync body pure d a b.
   source_promiseRefines size sync(body d a b)(\slots.pure slots d a b) ==>
   source_promiseRefines size sync(source_promiseMemoBinary body d a b)
    (\slots.source_cachedMemoBinary(pure slots)d a b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_REFINES] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_MEMO_BINARY;SOURCE_CACHED_MEMO_BINARY] THEN
  STRUCT_CASES_TAC(ISPEC `source_modeBinary(source_cachedActive st)(a,b)`(cases "option")) THEN
  REWRITE_TAC[SOURCE_PROMISE_BIND;SOURCE_PROMISE_LIFT;SOURCE_CACHED_PURE;SOURCE_FORCE_RUN] THEN
  STRIP_TAC THEN REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
  ASM_MESON_TAC[SOURCE_FORCE_RUN_GOOD;SOURCE_FORCE_RUN_APPEND;SOURCE_FORCE_RUN;
   SOURCE_BIND_INL;SOURCE_BIND_INR;FST;SND]);;
let SOURCE_PROMISE_WITH_EAGER = new_definition
 `source_promiseWithEager mode body st before commands result after <=>
   let entry=source_cachedEnterEager(source_eagerMode mode)st in
   ?raw.body(SND entry)before commands raw after /\
    result=(match raw with INL err -> INL err | INR(value,next) ->
      INR(value,source_cachedLeaveEager next(FST entry)))`;;
let SOURCE_PROMISE_WITH_EAGER_REFINES = prove
 (`!size sync mode body pure.source_promiseRefines size sync body pure ==>
   source_promiseRefines size sync(source_promiseWithEager mode body)
    (\slots.source_cachedWithEager mode(pure slots))`,
  REWRITE_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_WITH_EAGER;SOURCE_CACHED_WITH_EAGER;
   LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[]);;
let source_actual_promise_state_composition_theorems=[
 "SOURCE_PROMISE_LIFT_REFINES",SOURCE_PROMISE_LIFT_REFINES;
 "SOURCE_PROMISE_BIND_REFINES",SOURCE_PROMISE_BIND_REFINES;
 "SOURCE_PROMISE_TYPE_REFINES",SOURCE_PROMISE_TYPE_REFINES;
 "SOURCE_PROMISE_VALUE_REFINES",SOURCE_PROMISE_VALUE_REFINES;
 "SOURCE_PROMISE_RULE_REFINES",SOURCE_PROMISE_RULE_REFINES;
 "SOURCE_PROMISE_MEMO_UNARY_REFINES",SOURCE_PROMISE_MEMO_UNARY_REFINES;
 "SOURCE_PROMISE_MEMO_BINARY_REFINES",SOURCE_PROMISE_MEMO_BINARY_REFINES;
 "SOURCE_PROMISE_WITH_EAGER_REFINES",SOURCE_PROMISE_WITH_EAGER_REFINES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL PROMISE STATE COMPOSITION VERIFIED] %s\n%!" name)source_actual_promise_state_composition_theorems;;
