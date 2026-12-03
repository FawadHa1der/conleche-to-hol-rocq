(* Value/control projection of the pinned task_manager::resolve. A single
   shared mutex protects all promise keys. The unlocked fast check and
   locked recheck are separate transitions; publication and deactivation
   both use them. NONE is unresolved, SOME NONE is resolved abandonment.
   Native addresses, atomic memory ordering, marking/refcounts and task
   dependency propagation are additional implementation refinements. *)
open Con_leche;;
open Source_table_records;;
new_type_abbrev("source_promise_payload",`:constant_info list#source_proj_table list`);;
let source_promise_phase_INDUCT,source_promise_phase_RECURSION = define_type
 "source_promise_phase = SourcePromiseIdle | SourcePromiseFast num (source_promise_payload option) | SourcePromiseWaiting num (source_promise_payload option) | SourcePromiseChecking num (source_promise_payload option) | SourcePromisePublishing num (source_promise_payload option) | SourcePromiseUnlocking | SourcePromiseDone";;
let source_promise_state_INDUCT,source_promise_state_RECURSION = define_type
 "source_promise_state = SourcePromiseState (num->(source_promise_payload option) option) (num option) (num->source_promise_phase)";;
let SOURCE_PROMISE_CELLS = new_recursive_definition source_promise_state_RECURSION
 `!cells lock threads.source_promiseCells(SourcePromiseState cells lock threads)=cells`;;
let SOURCE_PROMISE_MUTEX = new_recursive_definition source_promise_state_RECURSION
 `!cells lock threads.source_promiseMutex(SourcePromiseState cells lock threads)=lock`;;
let SOURCE_PROMISE_THREADS = new_recursive_definition source_promise_state_RECURSION
 `!cells lock threads.source_promiseThreads(SourcePromiseState cells lock threads)=threads`;;
let SOURCE_PROMISE_REPLACE = new_definition
 `source_promiseReplace (xs:num->A) key value= \j.if j=key then value else xs j`;;
let SOURCE_PROMISE_CHANGE = new_definition
 `source_promiseChange s actor phase cells lock=
   SourcePromiseState cells lock(source_promiseReplace(source_promiseThreads s)actor phase)`;;
let SOURCE_PROMISE_UPDATE = new_definition
 `source_promiseUpdate s actor phase=
   source_promiseChange s actor phase(source_promiseCells s)(source_promiseMutex s)`;;
let SOURCE_PROMISE_INITIAL = new_definition
 `source_promiseInitial=SourcePromiseState(\k.NONE)NONE(\w.SourcePromiseIdle)`;;
let SOURCE_PROMISE_OWNS = new_recursive_definition source_promise_phase_RECURSION
 `source_promiseOwns SourcePromiseIdle=F /\
  (!k v.source_promiseOwns(SourcePromiseFast k v)=F) /\
  (!k v.source_promiseOwns(SourcePromiseWaiting k v)=F) /\
  (!k v.source_promiseOwns(SourcePromiseChecking k v)=T) /\
  (!k v.source_promiseOwns(SourcePromisePublishing k v)=T) /\
  source_promiseOwns SourcePromiseUnlocking=T /\ source_promiseOwns SourcePromiseDone=F`;;
let SOURCE_PROMISE_GOOD = new_definition
 `source_promiseGood s <=>
   (!actor.source_promiseOwns(source_promiseThreads s actor) <=> source_promiseMutex s=SOME actor) /\
   (!actor k v.source_promiseThreads s actor=SourcePromisePublishing k v ==> source_promiseCells s k=NONE)`;;
let source_promise_event_INDUCT,source_promise_event_RECURSION = define_type
 "source_promise_event = SourcePromiseSilent | SourcePromisePublished num (source_promise_payload option) | SourcePromiseIgnored num (source_promise_payload option)";;
let SOURCE_PROMISE_INVOKE = new_definition
 `source_promiseInvoke actor k value s=
   if source_promiseThreads s actor=SourcePromiseIdle \/ source_promiseThreads s actor=SourcePromiseDone
   then SOME(source_promiseUpdate s actor(SourcePromiseFast k value)) else NONE`;;
let SOURCE_PROMISE_TICK = new_definition
 `source_promiseTick actor s=
   match source_promiseThreads s actor with
    SourcePromiseIdle -> NONE | SourcePromiseDone -> NONE
    | SourcePromiseFast k value ->
      if source_promiseCells s k=NONE
      then SOME(source_promiseUpdate s actor(SourcePromiseWaiting k value),SourcePromiseSilent)
      else SOME(source_promiseUpdate s actor SourcePromiseDone,SourcePromiseIgnored k value)
    | SourcePromiseWaiting k value ->
      if source_promiseMutex s=NONE
      then SOME(source_promiseChange s actor(SourcePromiseChecking k value)(source_promiseCells s)(SOME actor),SourcePromiseSilent)
      else SOME(s,SourcePromiseSilent)
    | SourcePromiseChecking k value ->
      if source_promiseCells s k=NONE
      then SOME(source_promiseUpdate s actor(SourcePromisePublishing k value),SourcePromiseSilent)
      else SOME(source_promiseUpdate s actor SourcePromiseUnlocking,SourcePromiseIgnored k value)
    | SourcePromisePublishing k value ->
      SOME(source_promiseChange s actor SourcePromiseUnlocking
       (source_promiseReplace(source_promiseCells s)k(SOME value))(source_promiseMutex s),SourcePromisePublished k value)
    | SourcePromiseUnlocking ->
      SOME(source_promiseChange s actor SourcePromiseDone(source_promiseCells s)NONE,SourcePromiseSilent)`;;
let () = Printf.printf "[SOURCE PROMISE STAGE] SOURCE_PROMISE_REPLACE_AT\n%!";;
let SOURCE_PROMISE_REPLACE_AT = prove
 (`!(xs:num->A)k value.source_promiseReplace xs k value k=value`,
  REWRITE_TAC[SOURCE_PROMISE_REPLACE]);;
let () = Printf.printf "[SOURCE PROMISE STAGE] SOURCE_PROMISE_REPLACE_OTHER\n%!";;
let SOURCE_PROMISE_REPLACE_OTHER = prove
 (`!(xs:num->A)k value j. ~(j=k) ==> source_promiseReplace xs k value j=xs j`,
  SIMP_TAC[SOURCE_PROMISE_REPLACE]);;
let () = Printf.printf "[SOURCE PROMISE STAGE] SOURCE_PROMISE_INITIAL_GOOD\n%!";;
let SOURCE_PROMISE_INITIAL_GOOD = prove
 (`source_promiseGood source_promiseInitial`,
  REWRITE_TAC[SOURCE_PROMISE_GOOD;SOURCE_PROMISE_INITIAL;SOURCE_PROMISE_CELLS;SOURCE_PROMISE_MUTEX;
   SOURCE_PROMISE_THREADS;SOURCE_PROMISE_OWNS;distinctness "option";distinctness "source_promise_phase"]);;
let () = Printf.printf "[SOURCE PROMISE STAGE] SOURCE_PROMISE_OTHER_NOT_OWNER\n%!";;
let SOURCE_PROMISE_OTHER_NOT_OWNER = prove
 (`!s actor.source_promiseGood s /\ source_promiseMutex s=SOME actor ==>
   !other. ~(other=actor) ==> ~source_promiseOwns(source_promiseThreads s other)`,
  REWRITE_TAC[SOURCE_PROMISE_GOOD] THEN MESON_TAC[injectivity "option"]);;
let () = Printf.printf "[SOURCE PROMISE STAGE] SOURCE_PROMISE_QUIET\n%!";;
let SOURCE_PROMISE_QUIET = prove
 (`!s actor phase.source_promiseGood s /\ ~source_promiseOwns(source_promiseThreads s actor) /\
   ~source_promiseOwns phase /\ (!k v. ~(phase=SourcePromisePublishing k v)) ==>
   source_promiseGood(source_promiseUpdate s actor phase)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_GOOD;SOURCE_PROMISE_UPDATE;SOURCE_PROMISE_CHANGE;
   SOURCE_PROMISE_CELLS;SOURCE_PROMISE_MUTEX;SOURCE_PROMISE_THREADS;SOURCE_PROMISE_REPLACE] THEN
  STRIP_TAC THEN CONJ_TAC THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let () = Printf.printf "[SOURCE PROMISE STAGE] SOURCE_PROMISE_ACQUIRE\n%!";;
let SOURCE_PROMISE_ACQUIRE = prove
 (`!s actor phase.source_promiseGood s /\ source_promiseMutex s=NONE /\ source_promiseOwns phase /\
   (!k v.phase=SourcePromisePublishing k v ==> source_promiseCells s k=NONE) ==>
   source_promiseGood(source_promiseChange s actor phase(source_promiseCells s)(SOME actor))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_GOOD;SOURCE_PROMISE_CHANGE;SOURCE_PROMISE_CELLS;
   SOURCE_PROMISE_MUTEX;SOURCE_PROMISE_THREADS;SOURCE_PROMISE_REPLACE] THEN STRIP_TAC THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[distinctness "option";injectivity "option"]);;
let () = Printf.printf "[SOURCE PROMISE STAGE] SOURCE_PROMISE_HELD\n%!";;
let SOURCE_PROMISE_HELD = prove
 (`!s actor phase cells.source_promiseGood s /\ source_promiseMutex s=SOME actor /\ source_promiseOwns phase /\
   (!k v.phase=SourcePromisePublishing k v ==> cells k=NONE) ==>
   source_promiseGood(source_promiseChange s actor phase cells(source_promiseMutex s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_PROMISE_GOOD;SOURCE_PROMISE_CHANGE;
   SOURCE_PROMISE_CELLS;SOURCE_PROMISE_MUTEX;SOURCE_PROMISE_THREADS;SOURCE_PROMISE_REPLACE] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_PROMISE_GOOD;SOURCE_PROMISE_OWNS;injectivity "option"]);;
let () = Printf.printf "[SOURCE PROMISE STAGE] SOURCE_PROMISE_RELEASE\n%!";;
let SOURCE_PROMISE_RELEASE = prove
 (`!s actor.source_promiseGood s /\ source_promiseMutex s=SOME actor ==>
   source_promiseGood(source_promiseChange s actor SourcePromiseDone(source_promiseCells s)NONE)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_PROMISE_GOOD;SOURCE_PROMISE_CHANGE;
   SOURCE_PROMISE_CELLS;SOURCE_PROMISE_MUTEX;SOURCE_PROMISE_THREADS;SOURCE_PROMISE_REPLACE] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[SOURCE_PROMISE_OWNS;distinctness "source_promise_phase";distinctness "option"] THEN
  ASM_MESON_TAC[SOURCE_PROMISE_GOOD;SOURCE_PROMISE_OWNS;injectivity "option"]);;
let () = Printf.printf "[SOURCE PROMISE STAGE] SOURCE_PROMISE_INVOKE_GOOD\n%!";;
let SOURCE_PROMISE_INVOKE_GOOD = prove
 (`!s actor k value out.source_promiseGood s /\ source_promiseInvoke actor k value s=SOME out ==>
   source_promiseGood out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_INVOKE] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[distinctness "option";injectivity "option"] THEN
  ASM_MESON_TAC[SOURCE_PROMISE_QUIET;SOURCE_PROMISE_OWNS;distinctness "source_promise_phase"]);;
let () = Printf.printf "[SOURCE PROMISE STAGE] SOURCE_PROMISE_TICK_GOOD\n%!";;
let SOURCE_PROMISE_TICK_GOOD = prove
 (`!s actor out event.source_promiseGood s /\ source_promiseTick actor s=SOME(out,event) ==>
   source_promiseGood out`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[SOURCE_PROMISE_TICK] THEN
  STRUCT_CASES_THEN (fun th -> ASSUME_TAC th THEN SUBST1_TAC th)
   (ISPEC `source_promiseThreads s actor`(cases "source_promise_phase")) THEN
  REWRITE_TAC[distinctness "option"] THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "option";PAIR_EQ] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) (K ALL_TAC)) THEN
    MATCH_MP_TAC SOURCE_PROMISE_QUIET THEN
    ASM_REWRITE_TAC[SOURCE_PROMISE_OWNS;distinctness "source_promise_phase"];
    COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "option";PAIR_EQ] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) (K ALL_TAC)) THENL
     [MATCH_MP_TAC SOURCE_PROMISE_ACQUIRE THEN
      ASM_REWRITE_TAC[SOURCE_PROMISE_OWNS;distinctness "source_promise_phase"];
      ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `source_promiseMutex s=SOME actor` ASSUME_TAC THENL
     [UNDISCH_TAC `source_promiseGood s` THEN REWRITE_TAC[SOURCE_PROMISE_GOOD] THEN
      DISCH_THEN(MP_TAC o SPEC `actor:num` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[SOURCE_PROMISE_OWNS];ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "option";PAIR_EQ] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) (K ALL_TAC)) THEN
    REWRITE_TAC[SOURCE_PROMISE_UPDATE] THEN
    MATCH_MP_TAC SOURCE_PROMISE_HELD THEN
    ASM_SIMP_TAC[SOURCE_PROMISE_OWNS;distinctness "source_promise_phase";
      injectivity "source_promise_phase"] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC)) THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `source_promiseMutex s=SOME actor` ASSUME_TAC THENL
     [UNDISCH_TAC `source_promiseGood s` THEN REWRITE_TAC[SOURCE_PROMISE_GOOD] THEN
      DISCH_THEN(MP_TAC o SPEC `actor:num` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[SOURCE_PROMISE_OWNS];ALL_TAC] THEN
    REWRITE_TAC[injectivity "option";PAIR_EQ] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) (K ALL_TAC)) THEN
    MATCH_MP_TAC SOURCE_PROMISE_HELD THEN
    ASM_REWRITE_TAC[SOURCE_PROMISE_OWNS;distinctness "source_promise_phase"];
    SUBGOAL_THEN `source_promiseMutex s=SOME actor` ASSUME_TAC THENL
     [UNDISCH_TAC `source_promiseGood s` THEN REWRITE_TAC[SOURCE_PROMISE_GOOD] THEN
      DISCH_THEN(MP_TAC o SPEC `actor:num` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[SOURCE_PROMISE_OWNS];ALL_TAC] THEN
    REWRITE_TAC[injectivity "option";PAIR_EQ] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) (K ALL_TAC)) THEN
    MATCH_MP_TAC SOURCE_PROMISE_RELEASE THEN ASM_REWRITE_TAC[]]);;
let () = Printf.printf "[SOURCE PROMISE STAGE] SOURCE_PROMISE_INVOKE_RETAINS\n%!";;
let SOURCE_PROMISE_INVOKE_RETAINS = prove
 (`!s actor k value out index prior.source_promiseInvoke actor k value s=SOME out /\
   source_promiseCells s index=SOME prior ==> source_promiseCells out index=SOME prior`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_INVOKE;SOURCE_PROMISE_UPDATE;SOURCE_PROMISE_CHANGE;
   SOURCE_PROMISE_CELLS] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[distinctness "option";injectivity "option"] THEN MESON_TAC[SOURCE_PROMISE_CELLS]);;
let () = Printf.printf "[SOURCE PROMISE STAGE] SOURCE_PROMISE_TICK_RETAINS\n%!";;
let SOURCE_PROMISE_TICK_RETAINS = prove
 (`!s actor out event index prior.source_promiseGood s /\ source_promiseTick actor s=SOME(out,event) /\
   source_promiseCells s index=SOME prior ==> source_promiseCells out index=SOME prior`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[SOURCE_PROMISE_TICK] THEN
  STRUCT_CASES_THEN (fun th -> ASSUME_TAC th THEN SUBST1_TAC th)
   (ISPEC `source_promiseThreads s actor`(cases "source_promise_phase")) THEN
  REWRITE_TAC[distinctness "option"] THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "option";PAIR_EQ] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC)) THEN
    ASM_REWRITE_TAC[SOURCE_PROMISE_UPDATE;SOURCE_PROMISE_CHANGE;SOURCE_PROMISE_CELLS];
    COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "option";PAIR_EQ] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC)) THEN
    ASM_REWRITE_TAC[SOURCE_PROMISE_UPDATE;SOURCE_PROMISE_CHANGE;SOURCE_PROMISE_CELLS];
    COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "option";PAIR_EQ] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC)) THEN
    ASM_REWRITE_TAC[SOURCE_PROMISE_UPDATE;SOURCE_PROMISE_CHANGE;SOURCE_PROMISE_CELLS];
    REWRITE_TAC[injectivity "option";PAIR_EQ] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC)) THEN
    SUBGOAL_THEN `source_promiseCells s (a0:num)=NONE` ASSUME_TAC THENL
     [UNDISCH_TAC `source_promiseGood s` THEN REWRITE_TAC[SOURCE_PROMISE_GOOD] THEN
      DISCH_THEN(MP_TAC o SPECL
       [`actor:num`;`a0:num`;`a1:source_promise_payload option`] o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `~((index:num)=a0)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `source_promiseCells s (a0:num)=SOME prior` THEN
      ASM_REWRITE_TAC[distinctness "option"];ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_PROMISE_CHANGE;SOURCE_PROMISE_CELLS;SOURCE_PROMISE_REPLACE];
    REWRITE_TAC[injectivity "option";PAIR_EQ] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC)) THEN
    ASM_REWRITE_TAC[SOURCE_PROMISE_CHANGE;SOURCE_PROMISE_CELLS]]);;
let source_promise_command_INDUCT,source_promise_command_RECURSION = define_type
 "source_promise_command = SourcePromiseInvoke num num (source_promise_payload option) | SourcePromiseTick num source_promise_event";;
let SOURCE_PROMISE_STEP = new_definition
 `source_promiseStep command before after <=>
   (?actor k value.command=SourcePromiseInvoke actor k value /\ source_promiseInvoke actor k value before=SOME after) \/
   (?actor event.command=SourcePromiseTick actor event /\ source_promiseTick actor before=SOME(after,event))`;;
let SOURCE_PROMISE_RUN = new_recursive_definition list_RECURSION
 `(!before after.source_promiseRun [] before after <=> after=before) /\
  (!command rest before after.source_promiseRun(CONS command rest)before after <=>
    ?mid.source_promiseStep command before mid /\ source_promiseRun rest mid after)`;;
let () = Printf.printf "[SOURCE PROMISE STAGE] SOURCE_PROMISE_STEP_GOOD\n%!";;
let SOURCE_PROMISE_STEP_GOOD = prove
 (`!command before after.source_promiseGood before /\ source_promiseStep command before after ==>
   source_promiseGood after /\
   (!key value.source_promiseCells before key=SOME value ==> source_promiseCells after key=SOME value)`,
  REWRITE_TAC[SOURCE_PROMISE_STEP] THEN
  MESON_TAC[SOURCE_PROMISE_INVOKE_GOOD;SOURCE_PROMISE_TICK_GOOD;
   SOURCE_PROMISE_INVOKE_RETAINS;SOURCE_PROMISE_TICK_RETAINS]);;
let () = Printf.printf "[SOURCE PROMISE STAGE] SOURCE_PROMISE_RUN_FIRST_WINS\n%!";;
let SOURCE_PROMISE_RUN_FIRST_WINS = prove
 (`!commands before after.source_promiseGood before /\ source_promiseRun commands before after ==>
   source_promiseGood after /\
   (!key value.source_promiseCells before key=SOME value ==> source_promiseCells after key=SOME value)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_PROMISE_RUN] THEN
  ASM_MESON_TAC[SOURCE_PROMISE_STEP_GOOD]);;
let SOURCE_PROMISE_READ = new_definition
 `source_promiseRead s k=match source_promiseCells s k with
   NONE -> NONE | SOME value -> SOME(match value with NONE -> ([],[]) | SOME result -> result)`;;
let () = Printf.printf "[SOURCE PROMISE STAGE] SOURCE_PROMISE_READ_RESOLVED\n%!";;
let SOURCE_PROMISE_READ_RESOLVED = prove
 (`!s k value.source_promiseRead s k=SOME value <=>
   ?stored.source_promiseCells s k=SOME stored /\
    value=(match stored with NONE -> ([],[]) | SOME result -> result)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_READ] THEN
  STRUCT_CASES_TAC(ISPEC `source_promiseCells s k`(cases "option")) THEN
  REWRITE_TAC[distinctness "option";injectivity "option"] THEN
  STRUCT_CASES_TAC(ISPEC `a:source_promise_payload option`(cases "option")) THEN
  REWRITE_TAC[distinctness "option";injectivity "option"] THEN MESON_TAC[]);;
let () = Printf.printf "[SOURCE PROMISE STAGE] SOURCE_PROMISE_READ_STABLE\n%!";;
let SOURCE_PROMISE_READ_STABLE = prove
 (`!commands before after k value.source_promiseGood before /\ source_promiseRun commands before after /\
   source_promiseRead before k=SOME value ==> source_promiseRead after k=SOME value`,
  REWRITE_TAC[SOURCE_PROMISE_READ_RESOLVED] THEN MESON_TAC[SOURCE_PROMISE_RUN_FIRST_WINS]);;
let SOURCE_PROMISE_SNAPSHOT = new_definition
 `source_promiseSnapshot n s=list_of_seq
   (\k.match source_promiseRead s k with NONE -> ([],[]) | SOME value -> value)n`;;
let () = Printf.printf "[SOURCE PROMISE STAGE] SOURCE_PROMISE_READ_FINAL\n%!";;
let SOURCE_PROMISE_READ_FINAL = prove
 (`!commands n before after k value.source_promiseGood before /\
   source_promiseRun commands before after /\ k<n /\ source_promiseRead before k=SOME value ==>
   EL k(source_promiseSnapshot n after)=value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_promiseRead after k=SOME value` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_PROMISE_READ_STABLE];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_PROMISE_SNAPSHOT;EL_LIST_OF_SEQ]);;
let () = Printf.printf "[SOURCE PROMISE STAGE] SOURCE_PROMISE_PUBLISHED_FIRST\n%!";;
let SOURCE_PROMISE_PUBLISHED_FIRST = prove
 (`!s actor out k value.source_promiseGood s /\
   source_promiseTick actor s=SOME(out,SourcePromisePublished k value) ==>
   source_promiseCells s k=NONE /\ source_promiseCells out k=SOME value /\
   (!j. ~(j=k) ==> source_promiseCells out j=source_promiseCells s j)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[SOURCE_PROMISE_TICK] THEN
  STRUCT_CASES_THEN (fun th -> ASSUME_TAC th THEN SUBST1_TAC th)
   (ISPEC `source_promiseThreads s actor`(cases "source_promise_phase")) THEN
  REWRITE_TAC[distinctness "option"] THENL
   [COND_CASES_TAC THEN
    ASM_REWRITE_TAC[injectivity "option";PAIR_EQ;distinctness "source_promise_event"];
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[injectivity "option";PAIR_EQ;distinctness "source_promise_event"];
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[injectivity "option";PAIR_EQ;distinctness "source_promise_event"];
    REWRITE_TAC[injectivity "option";PAIR_EQ;injectivity "source_promise_event"] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM)
     (CONJUNCTS_THEN2 SUBST_ALL_TAC SUBST_ALL_TAC)) THEN
    SUBGOAL_THEN `source_promiseCells s k=NONE` ASSUME_TAC THENL
     [UNDISCH_TAC `source_promiseGood s` THEN REWRITE_TAC[SOURCE_PROMISE_GOOD] THEN
      DISCH_THEN(MP_TAC o SPECL
       [`actor:num`;`k:num`;`value:source_promise_payload option`] o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[];CONJ_TAC THENL
     [REWRITE_TAC[SOURCE_PROMISE_CHANGE;SOURCE_PROMISE_CELLS;SOURCE_PROMISE_REPLACE_AT];
      GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_PROMISE_CHANGE;SOURCE_PROMISE_CELLS] THEN
      MATCH_MP_TAC SOURCE_PROMISE_REPLACE_OTHER THEN ASM_REWRITE_TAC[]]];
    REWRITE_TAC[injectivity "option";PAIR_EQ;distinctness "source_promise_event"]]);;
let SOURCE_PROMISE_DRIVE = new_recursive_definition num_RECURSION
 `(!actor s.source_promiseDrive 0 actor s=NONE) /\
  (!ticks actor s.source_promiseDrive(SUC ticks)actor s=
   match source_promiseTick actor s with NONE -> NONE | SOME(out,event) ->
    if source_promiseThreads out actor=SourcePromiseDone then SOME out
    else source_promiseDrive ticks actor out)`;;
let SOURCE_PROMISE_CALL = new_definition
 `source_promiseCall actor key value s=
   match source_promiseInvoke actor key value s with NONE -> NONE | SOME start ->
    source_promiseDrive 5 actor start`;;
let SOURCE_PROMISE_FIRST = new_definition
 `source_promiseFirst old value=if old=NONE then SOME value else old`;;
let () = Printf.printf "[SOURCE PROMISE STAGE] SOURCE_PROMISE_DRIVE_HISTORY\n%!";;
let SOURCE_PROMISE_DRIVE_HISTORY = prove
 (`!ticks actor before after.source_promiseDrive ticks actor before=SOME after ==>
   ?commands.source_promiseRun commands before after`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_PROMISE_DRIVE;distinctness "option"];ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "drive_history_ih") THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_DRIVE] THEN
  STRUCT_CASES_THEN (fun th -> ASSUME_TAC th THEN SUBST1_TAC th)
   (ISPEC `source_promiseTick actor before`(cases "option")) THEN
  REWRITE_TAC[distinctness "option"] THEN
  MP_TAC(ISPEC `a:source_promise_state#source_promise_event`PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `mid:source_promise_state`
   (X_CHOOSE_THEN `event:source_promise_event` SUBST_ALL_TAC)) THEN
  REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[injectivity "option"] THENL
   [DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    EXISTS_TAC `[SourcePromiseTick actor event]` THEN REWRITE_TAC[SOURCE_PROMISE_RUN] THEN
    EXISTS_TAC `mid:source_promise_state` THEN CONJ_TAC THENL
     [REWRITE_TAC[SOURCE_PROMISE_STEP] THEN DISJ2_TAC THEN
      MAP_EVERY EXISTS_TAC [`actor:num`;`event:source_promise_event`] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SOURCE_PROMISE_RUN]];
    DISCH_TAC THEN
    USE_THEN "drive_history_ih" (MP_TAC o SPECL
     [`actor:num`;`mid:source_promise_state`;`after:source_promise_state`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `commands:source_promise_command list`) THEN
    EXISTS_TAC `CONS(SourcePromiseTick actor event)commands` THEN
    REWRITE_TAC[SOURCE_PROMISE_RUN] THEN EXISTS_TAC `mid:source_promise_state` THEN CONJ_TAC THENL
     [REWRITE_TAC[SOURCE_PROMISE_STEP] THEN DISJ2_TAC THEN
      MAP_EVERY EXISTS_TAC [`actor:num`;`event:source_promise_event`] THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]]]);;
let () = Printf.printf "[SOURCE PROMISE STAGE] SOURCE_PROMISE_CALL_HISTORY\n%!";;
let SOURCE_PROMISE_CALL_HISTORY = prove
 (`!actor k value before after.source_promiseCall actor k value before=SOME after ==>
   ?commands.source_promiseRun commands before after`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_CALL] THEN
  STRUCT_CASES_THEN (fun th -> ASSUME_TAC th THEN SUBST1_TAC th)
   (ISPEC `source_promiseInvoke actor k value before`(cases "option")) THEN
  REWRITE_TAC[distinctness "option"] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (SPECL
   [`5`;`actor:num`;`a:source_promise_state`;`after:source_promise_state`]
   SOURCE_PROMISE_DRIVE_HISTORY)) THEN
  DISCH_THEN(X_CHOOSE_TAC `commands:source_promise_command list`) THEN
  EXISTS_TAC `CONS(SourcePromiseInvoke actor k value)commands` THEN
  REWRITE_TAC[SOURCE_PROMISE_RUN] THEN EXISTS_TAC `a:source_promise_state` THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_PROMISE_STEP] THEN DISJ1_TAC THEN
    MAP_EVERY EXISTS_TAC [`actor:num`;`k:num`;`value:source_promise_payload option`] THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;
let () = Printf.printf "[SOURCE PROMISE STAGE] SOURCE_PROMISE_CALL_COMPLETE\n%!";;
let SOURCE_PROMISE_CALL_COMPLETE = prove
 (`!s actor k value.source_promiseMutex s=NONE /\
   (source_promiseThreads s actor=SourcePromiseIdle \/ source_promiseThreads s actor=SourcePromiseDone) ==>
   ?out.source_promiseCall actor k value s=SOME out /\
    source_promiseCells out k=source_promiseFirst(source_promiseCells s k)value /\
    source_promiseMutex out=NONE /\ source_promiseThreads out actor=SourcePromiseDone /\
    (!j. ~(j=k) ==> source_promiseCells out j=source_promiseCells s j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `source_promiseCells s k=NONE` THEN
  ASM_REWRITE_TAC[SOURCE_PROMISE_CALL;SOURCE_PROMISE_INVOKE;
   EQT_ELIM(NUM_REDUCE_CONV `5=SUC(SUC(SUC(SUC(SUC 0))))`);SOURCE_PROMISE_DRIVE;
   SOURCE_PROMISE_TICK;SOURCE_PROMISE_UPDATE;SOURCE_PROMISE_CHANGE;
   SOURCE_PROMISE_CELLS;SOURCE_PROMISE_MUTEX;SOURCE_PROMISE_THREADS;SOURCE_PROMISE_REPLACE;
   SOURCE_PROMISE_FIRST;distinctness "source_promise_phase";distinctness "option";
   injectivity "option"] THEN
  MESON_TAC[SOURCE_PROMISE_CELLS;SOURCE_PROMISE_MUTEX;SOURCE_PROMISE_THREADS]);;
let source_actual_promise_protocol_theorems=[
 "SOURCE_PROMISE_REPLACE_AT",SOURCE_PROMISE_REPLACE_AT;
 "SOURCE_PROMISE_REPLACE_OTHER",SOURCE_PROMISE_REPLACE_OTHER;
 "SOURCE_PROMISE_INITIAL_GOOD",SOURCE_PROMISE_INITIAL_GOOD;
 "SOURCE_PROMISE_OTHER_NOT_OWNER",SOURCE_PROMISE_OTHER_NOT_OWNER;
 "SOURCE_PROMISE_QUIET",SOURCE_PROMISE_QUIET;
 "SOURCE_PROMISE_ACQUIRE",SOURCE_PROMISE_ACQUIRE;
 "SOURCE_PROMISE_HELD",SOURCE_PROMISE_HELD;
 "SOURCE_PROMISE_RELEASE",SOURCE_PROMISE_RELEASE;
 "SOURCE_PROMISE_INVOKE_GOOD",SOURCE_PROMISE_INVOKE_GOOD;
 "SOURCE_PROMISE_TICK_GOOD",SOURCE_PROMISE_TICK_GOOD;
 "SOURCE_PROMISE_INVOKE_RETAINS",SOURCE_PROMISE_INVOKE_RETAINS;
 "SOURCE_PROMISE_TICK_RETAINS",SOURCE_PROMISE_TICK_RETAINS;
 "SOURCE_PROMISE_STEP_GOOD",SOURCE_PROMISE_STEP_GOOD;
 "SOURCE_PROMISE_RUN_FIRST_WINS",SOURCE_PROMISE_RUN_FIRST_WINS;
 "SOURCE_PROMISE_READ_RESOLVED",SOURCE_PROMISE_READ_RESOLVED;
 "SOURCE_PROMISE_READ_STABLE",SOURCE_PROMISE_READ_STABLE;
 "SOURCE_PROMISE_READ_FINAL",SOURCE_PROMISE_READ_FINAL;
 "SOURCE_PROMISE_PUBLISHED_FIRST",SOURCE_PROMISE_PUBLISHED_FIRST;
 "SOURCE_PROMISE_DRIVE_HISTORY",SOURCE_PROMISE_DRIVE_HISTORY;
 "SOURCE_PROMISE_CALL_HISTORY",SOURCE_PROMISE_CALL_HISTORY;
 "SOURCE_PROMISE_CALL_COMPLETE",SOURCE_PROMISE_CALL_COMPLETE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL PROMISE PROTOCOL VERIFIED] %s\n%!" name)source_actual_promise_protocol_theorems;;
