(* Slot thunk value/control instructions from lean_thunk_get_core and
   slotChunk's (promise.result?.get).getD ([],[]). Atomic closure exchange,
   the sole evaluator, marking, cache publication, wait/yield and returned
   values are separate events. TaskWait records a blocked Task.get without
   inventing a value; the mutex/condition-variable/in-pool scheduler inside
   wait_for and native object ownership are separate refinements. *)
open Con_leche;;
open Source_actual_promise_protocol;;
let source_force_phase_INDUCT,source_force_phase_RECURSION = define_type
 "source_force_phase = SourceForceIdle | SourceForceExchange num | SourceForceOwnerWait num | SourceForceMark num source_promise_payload | SourceForceStore num source_promise_payload | SourceForceAwait num | SourceForceReturn num source_promise_payload | SourceForceDone num source_promise_payload | SourceForcePanicked num";;
let source_force_state_INDUCT,source_force_state_RECURSION = define_type
 "source_force_state = SourceForceState source_promise_state (num->num option) (num->source_promise_payload option) (num->source_force_phase)";;
let SOURCE_FORCE_PROMISES = new_recursive_definition source_force_state_RECURSION
 `!promises owners cache threads.source_forcePromises(SourceForceState promises owners cache threads)=promises`;;
let SOURCE_FORCE_OWNERS = new_recursive_definition source_force_state_RECURSION
 `!promises owners cache threads.source_forceOwners(SourceForceState promises owners cache threads)=owners`;;
let SOURCE_FORCE_CACHE = new_recursive_definition source_force_state_RECURSION
 `!promises owners cache threads.source_forceCache(SourceForceState promises owners cache threads)=cache`;;
let SOURCE_FORCE_THREADS = new_recursive_definition source_force_state_RECURSION
 `!promises owners cache threads.source_forceThreads(SourceForceState promises owners cache threads)=threads`;;
let SOURCE_FORCE_INITIAL = new_definition
 `source_forceInitial=SourceForceState source_promiseInitial(\k.NONE)(\k.NONE)(\actor.SourceForceIdle)`;;
let SOURCE_FORCE_UPDATE = new_definition
 `source_forceUpdate s actor phase=SourceForceState(source_forcePromises s)(source_forceOwners s)
   (source_forceCache s)(source_promiseReplace(source_forceThreads s)actor phase)`;;
let SOURCE_FORCE_VALUE_PHASE = new_recursive_definition source_force_phase_RECURSION
 `(!k v.source_forceValuePhase(SourceForceMark k v)=SOME(k,v)) /\
  (!k v.source_forceValuePhase(SourceForceStore k v)=SOME(k,v)) /\
  (!k v.source_forceValuePhase(SourceForceReturn k v)=SOME(k,v)) /\
  (!k v.source_forceValuePhase(SourceForceDone k v)=SOME(k,v)) /\
  source_forceValuePhase SourceForceIdle=NONE /\
  (!k.source_forceValuePhase(SourceForceExchange k)=NONE) /\
  (!k.source_forceValuePhase(SourceForceOwnerWait k)=NONE) /\
  (!k.source_forceValuePhase(SourceForceAwait k)=NONE) /\
  (!k.source_forceValuePhase(SourceForcePanicked k)=NONE)`;;
let SOURCE_FORCE_GOOD = new_definition
 `source_forceGood s <=> source_promiseGood(source_forcePromises s) /\
   (!k value.source_forceCache s k=SOME value ==> source_promiseRead(source_forcePromises s)k=SOME value) /\
   (!actor k value.source_forceValuePhase(source_forceThreads s actor)=SOME(k,value) ==>
    source_promiseRead(source_forcePromises s)k=SOME value)`;;
let source_force_command_INDUCT,source_force_command_RECURSION = define_type
 "source_force_command = SourceForcePromise source_promise_command | SourceForceInvoke num num | SourceForceClaim num num bool | SourceForceGet num num source_promise_payload | SourceForceTaskWait num num | SourceForceSyncPanic num num | SourceForceMarkValue num num source_promise_payload | SourceForceCacheStore num num source_promise_payload | SourceForceYield num num | SourceForceCached num num source_promise_payload | SourceForceReturned num num source_promise_payload";;
let SOURCE_FORCE_STEP = new_definition
 `source_forceStep n sync command s out <=>
   (?pc promises.command=SourceForcePromise pc /\ source_promiseStep pc(source_forcePromises s)promises /\
    out=SourceForceState promises(source_forceOwners s)(source_forceCache s)(source_forceThreads s)) \/
   (?actor k.k<n /\ command=SourceForceInvoke actor k /\
    (source_forceThreads s actor=SourceForceIdle \/
     ?old value.source_forceThreads s actor=SourceForceDone old value) /\
    out=source_forceUpdate s actor(SourceForceExchange k)) \/
   (?actor k.source_forceThreads s actor=SourceForceExchange k /\ source_forceOwners s k=NONE /\
    command=SourceForceClaim actor k T /\
    out=SourceForceState(source_forcePromises s)(source_promiseReplace(source_forceOwners s)k(SOME actor))
     (source_forceCache s)(source_promiseReplace(source_forceThreads s)actor(SourceForceOwnerWait k))) \/
   (?actor k.source_forceThreads s actor=SourceForceExchange k /\ ~(source_forceOwners s k=NONE) /\
    command=SourceForceClaim actor k F /\ out=source_forceUpdate s actor(SourceForceAwait k)) \/
   (?actor k value.source_forceThreads s actor=SourceForceOwnerWait k /\
    source_promiseRead(source_forcePromises s)k=SOME value /\ command=SourceForceGet actor k value /\
    out=source_forceUpdate s actor(SourceForceMark k value)) \/
   (?actor k.source_forceThreads s actor=SourceForceOwnerWait k /\
    source_promiseRead(source_forcePromises s)k=NONE /\ ~sync actor /\
    command=SourceForceTaskWait actor k /\ out=s) \/
   (?actor k.source_forceThreads s actor=SourceForceOwnerWait k /\
    source_promiseRead(source_forcePromises s)k=NONE /\ sync actor /\
    command=SourceForceSyncPanic actor k /\ out=source_forceUpdate s actor(SourceForcePanicked k)) \/
   (?actor k value.source_forceThreads s actor=SourceForceMark k value /\
    command=SourceForceMarkValue actor k value /\ out=source_forceUpdate s actor(SourceForceStore k value)) \/
   (?actor k value.source_forceThreads s actor=SourceForceStore k value /\
    source_forceCache s k=NONE /\ command=SourceForceCacheStore actor k value /\
    out=SourceForceState(source_forcePromises s)(source_forceOwners s)
     (source_promiseReplace(source_forceCache s)k(SOME value))
     (source_promiseReplace(source_forceThreads s)actor(SourceForceReturn k value))) \/
   (?actor k.source_forceThreads s actor=SourceForceAwait k /\ source_forceCache s k=NONE /\
    command=SourceForceYield actor k /\ out=s) \/
   (?actor k value.source_forceThreads s actor=SourceForceAwait k /\ source_forceCache s k=SOME value /\
    command=SourceForceCached actor k value /\ out=source_forceUpdate s actor(SourceForceReturn k value)) \/
   (?actor k value.source_forceThreads s actor=SourceForceReturn k value /\
    command=SourceForceReturned actor k value /\ out=source_forceUpdate s actor(SourceForceDone k value))`;;
let SOURCE_FORCE_RUN = new_recursive_definition list_RECURSION
 `(!n sync s out.source_forceRun n sync [] s out <=> out=s) /\
  (!command rest n sync s out.source_forceRun n sync(CONS command rest)s out <=>
    ?mid.source_forceStep n sync command s mid /\ source_forceRun n sync rest mid out)`;;
let () = Printf.printf "[SOURCE FORCE STAGE] SOURCE_FORCE_INITIAL_GOOD\n%!";;
let SOURCE_FORCE_INITIAL_GOOD = prove
 (`source_forceGood source_forceInitial`,
  REWRITE_TAC[SOURCE_FORCE_GOOD;SOURCE_FORCE_INITIAL;SOURCE_FORCE_PROMISES;SOURCE_FORCE_CACHE;
    SOURCE_FORCE_THREADS;SOURCE_FORCE_VALUE_PHASE;distinctness "option";SOURCE_PROMISE_INITIAL_GOOD]);;
let () = Printf.printf "[SOURCE FORCE STAGE] SOURCE_FORCE_PROMISE_READ_STEP\n%!";;
let SOURCE_FORCE_PROMISE_READ_STEP = prove
 (`!pc before after k value.source_promiseGood before /\ source_promiseStep pc before after /\
   source_promiseRead before k=SOME value ==> source_promiseRead after k=SOME value`,
  REWRITE_TAC[SOURCE_PROMISE_READ_RESOLVED] THEN MESON_TAC[SOURCE_PROMISE_STEP_GOOD]);;
let () = Printf.printf "[SOURCE FORCE STAGE] SOURCE_FORCE_STEP_GOOD\n%!";;
let SOURCE_FORCE_STEP_GOOD = prove
 (`!n sync command s out.source_forceGood s /\ source_forceStep n sync command s out ==>
   source_forceGood out`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "force_before_good") MP_TAC) THEN
  REWRITE_TAC[SOURCE_FORCE_STEP] THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (X_CHOOSE_THEN `pc:source_promise_command`
    (X_CHOOSE_THEN `promises:source_promise_state` STRIP_ASSUME_TAC))
   (LABEL_TAC "force_local_step")) THENL
   [USE_THEN "force_before_good"
     (STRIP_ASSUME_TAC o REWRITE_RULE[SOURCE_FORCE_GOOD]) THEN
    MP_TAC(SPECL[`pc:source_promise_command`;`source_forcePromises s`;
      `promises:source_promise_state`]SOURCE_PROMISE_STEP_GOOD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    ASM_REWRITE_TAC[SOURCE_FORCE_GOOD;SOURCE_FORCE_PROMISES;
      SOURCE_FORCE_CACHE;SOURCE_FORCE_THREADS] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC[`k:num`;`value:source_promise_payload`] THEN
      DISCH_THEN(LABEL_TAC "force_cache_guard") THEN
      MATCH_MP_TAC(SPECL[`pc:source_promise_command`;`source_forcePromises s`;
        `promises:source_promise_state`;`k:num`;`value:source_promise_payload`]
        SOURCE_FORCE_PROMISE_READ_STEP) THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "force_before_good" (fun good ->
       USE_THEN "force_cache_guard" (fun premise ->
        ACCEPT_TAC (MP
         (SPECL[`k:num`;`value:source_promise_payload`]
          (CONJUNCT1(CONJUNCT2(REWRITE_RULE[SOURCE_FORCE_GOOD]good))))
         premise)));
      MAP_EVERY X_GEN_TAC[`observer:num`;`k:num`;`value:source_promise_payload`] THEN
      DISCH_THEN(LABEL_TAC "force_phase_guard") THEN
      MATCH_MP_TAC(SPECL[`pc:source_promise_command`;`source_forcePromises s`;
        `promises:source_promise_state`;`k:num`;`value:source_promise_payload`]
        SOURCE_FORCE_PROMISE_READ_STEP) THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "force_before_good" (fun good ->
       USE_THEN "force_phase_guard" (fun premise ->
        ACCEPT_TAC (MP
         (SPECL[`observer:num`;`k:num`;`value:source_promise_payload`]
          (CONJUNCT2(CONJUNCT2(REWRITE_RULE[SOURCE_FORCE_GOOD]good))))
         premise)))];
    REMOVE_THEN "force_before_good"
     (STRIP_ASSUME_TAC o REWRITE_RULE[SOURCE_FORCE_GOOD]) THEN
    REMOVE_THEN "force_local_step" STRIP_ASSUME_TAC THEN
    ASM_REWRITE_TAC[SOURCE_FORCE_GOOD;SOURCE_FORCE_UPDATE;SOURCE_FORCE_PROMISES;
      SOURCE_FORCE_OWNERS;SOURCE_FORCE_CACHE;SOURCE_FORCE_THREADS;
      SOURCE_PROMISE_REPLACE] THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_FORCE_VALUE_PHASE;
      distinctness "option";injectivity "option";PAIR_EQ]) THEN
    REPEAT STRIP_TAC THEN
    ASM_MESON_TAC[SOURCE_FORCE_VALUE_PHASE;distinctness "option";
      injectivity "option";PAIR_EQ]]);;
let () = Printf.printf "[SOURCE FORCE STAGE] SOURCE_FORCE_STEP_READ_STABLE\n%!";;
let SOURCE_FORCE_STEP_READ_STABLE = prove
 (`!n sync command s out k value.source_forceGood s /\ source_forceStep n sync command s out /\
   source_promiseRead(source_forcePromises s)k=SOME value ==>
   source_promiseRead(source_forcePromises out)k=SOME value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FORCE_STEP] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[SOURCE_FORCE_UPDATE;SOURCE_FORCE_PROMISES] THEN
  ASM_MESON_TAC[SOURCE_FORCE_GOOD;SOURCE_FORCE_PROMISE_READ_STEP]);;
let () = Printf.printf "[SOURCE FORCE STAGE] SOURCE_FORCE_RUN_GOOD\n%!";;
let SOURCE_FORCE_RUN_GOOD = prove
 (`!commands n sync s out.source_forceGood s /\ source_forceRun n sync commands s out ==>
   source_forceGood out /\
   (!k value.source_promiseRead(source_forcePromises s)k=SOME value ==>
    source_promiseRead(source_forcePromises out)k=SOME value)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_FORCE_RUN] THEN
  ASM_MESON_TAC[SOURCE_FORCE_STEP_GOOD;SOURCE_FORCE_STEP_READ_STABLE]);;
let () = Printf.printf "[SOURCE FORCE STAGE] SOURCE_FORCE_RETURN_READ\n%!";;
let SOURCE_FORCE_RETURN_READ = prove
 (`!n sync s out actor k value.source_forceGood s /\
   source_forceStep n sync(SourceForceReturned actor k value)s out ==>
   source_promiseRead(source_forcePromises s)k=SOME value`,
  REWRITE_TAC[SOURCE_FORCE_STEP;distinctness "source_force_command";injectivity "source_force_command"] THEN
  MESON_TAC[SOURCE_FORCE_GOOD;SOURCE_FORCE_VALUE_PHASE]);;
let () = Printf.printf "[SOURCE FORCE STAGE] SOURCE_FORCE_RETURN_FINAL\n%!";;
let SOURCE_FORCE_RETURN_FINAL = prove
 (`!n sync s mid out actor k value rest.source_forceGood s /\ k<n /\
   source_forceStep n sync(SourceForceReturned actor k value)s mid /\
   source_forceRun n sync rest mid out ==>
   EL k(source_promiseSnapshot n(source_forcePromises out))=value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_promiseRead(source_forcePromises out)k=SOME value` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FORCE_RETURN_READ;SOURCE_FORCE_STEP_GOOD;SOURCE_FORCE_STEP_READ_STABLE;
      SOURCE_FORCE_RUN_GOOD];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_PROMISE_SNAPSHOT;EL_LIST_OF_SEQ]);;
let () = Printf.printf "[SOURCE FORCE STAGE] SOURCE_FORCE_RETURN_TRACE\n%!";;
let SOURCE_FORCE_RETURN_TRACE = prove
 (`!prefix n sync mid actor k value rest out.
   source_forceRun n sync prefix source_forceInitial mid /\ k<n /\
   source_forceRun n sync(CONS(SourceForceReturned actor k value)rest)mid out ==>
   EL k(source_promiseSnapshot n(source_forcePromises out))=value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`prefix:source_force_command list`;`n:num`;`sync:num->bool`;
    `source_forceInitial`;`mid:source_force_state`]SOURCE_FORCE_RUN_GOOD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_FORCE_INITIAL_GOOD];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  UNDISCH_TAC
   `source_forceRun n sync(CONS(SourceForceReturned actor k value)rest)mid out` THEN
  REWRITE_TAC[SOURCE_FORCE_RUN] THEN
  DISCH_THEN(X_CHOOSE_THEN `next:source_force_state` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(SPECL[`n:num`;`sync:num->bool`;`mid:source_force_state`;
    `next:source_force_state`;`out:source_force_state`;`actor:num`;`k:num`;
    `value:source_promise_payload`;`rest:source_force_command list`]
    SOURCE_FORCE_RETURN_FINAL) THEN ASM_REWRITE_TAC[]);;
let () = Printf.printf "[SOURCE FORCE STAGE] SOURCE_FORCE_UNRESOLVED_NO_GET\n%!";;
let SOURCE_FORCE_UNRESOLVED_NO_GET = prove
 (`!n sync s out actor k value.source_promiseCells(source_forcePromises s)k=NONE ==>
   ~source_forceStep n sync(SourceForceGet actor k value)s out`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_FORCE_STEP;distinctness "source_force_command";
    injectivity "source_force_command"] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num`
   (X_CHOOSE_THEN `j:num`
    (X_CHOOSE_THEN `v:source_promise_payload` STRIP_ASSUME_TAC))) THEN
  UNDISCH_TAC `actor=a:num` THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `k=j:num` THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `value=v:source_promise_payload` THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `source_promiseRead(source_forcePromises s)j=SOME v` THEN
  ASM_REWRITE_TAC[SOURCE_PROMISE_READ_RESOLVED;distinctness "option"]);;
let () = Printf.printf "[SOURCE FORCE STAGE] SOURCE_FORCE_ABANDONED_GET\n%!";;
let SOURCE_FORCE_ABANDONED_GET = prove
 (`!n sync s actor k.source_forceThreads s actor=SourceForceOwnerWait k /\
   source_promiseCells(source_forcePromises s)k=SOME NONE ==>
   source_forceStep n sync(SourceForceGet actor k([],[]))s
    (source_forceUpdate s actor(SourceForceMark k([],[])))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_FORCE_STEP] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN
  EXISTS_TAC `actor:num` THEN EXISTS_TAC `k:num` THEN
  EXISTS_TAC `([],[]):source_promise_payload` THEN
  ASM_REWRITE_TAC[SOURCE_PROMISE_READ]);;
let () = Printf.printf "[SOURCE FORCE STAGE] SOURCE_FORCE_RUN_APPEND\n%!";;
let SOURCE_FORCE_RUN_APPEND = prove
 (`!xs ys n sync s out.source_forceRun n sync(APPEND xs ys)s out <=>
   ?mid.source_forceRun n sync xs s mid /\ source_forceRun n sync ys mid out`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;SOURCE_FORCE_RUN] THEN MESON_TAC[]);;
let source_actual_promise_force_theorems=[
 "SOURCE_FORCE_INITIAL_GOOD",SOURCE_FORCE_INITIAL_GOOD;
 "SOURCE_FORCE_PROMISE_READ_STEP",SOURCE_FORCE_PROMISE_READ_STEP;
 "SOURCE_FORCE_STEP_GOOD",SOURCE_FORCE_STEP_GOOD;
 "SOURCE_FORCE_STEP_READ_STABLE",SOURCE_FORCE_STEP_READ_STABLE;
 "SOURCE_FORCE_RUN_GOOD",SOURCE_FORCE_RUN_GOOD;
 "SOURCE_FORCE_RETURN_READ",SOURCE_FORCE_RETURN_READ;
 "SOURCE_FORCE_RETURN_FINAL",SOURCE_FORCE_RETURN_FINAL;
 "SOURCE_FORCE_RETURN_TRACE",SOURCE_FORCE_RETURN_TRACE;
 "SOURCE_FORCE_UNRESOLVED_NO_GET",SOURCE_FORCE_UNRESOLVED_NO_GET;
 "SOURCE_FORCE_ABANDONED_GET",SOURCE_FORCE_ABANDONED_GET;
 "SOURCE_FORCE_RUN_APPEND",SOURCE_FORCE_RUN_APPEND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL PROMISE FORCE VERIFIED] %s\n%!" name)source_actual_promise_force_theorems;;
