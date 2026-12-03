(* Concrete FBase.find?/findTable? lookup control: base miss, visibility
   and slot bounds precede forcing. The completed thunk trace produces
   the slot value. No agreement function or completed-read oracle is an
   input. Whole cached-body projection to these primitives is separate. *)
open Con_leche;;
open Source_actual_promise_protocol;;
open Source_actual_promise_force;;
open Source_actual_cached_publication;;
open Source_indexed_env;;
open Source_table_records;;
let SOURCE_FORCE_SLOT_RUN = new_definition
 `source_forceSlotRun n sync actor k before commands value after <=>
   ?work.commands=CONS(SourceForceInvoke actor k)
    (APPEND work[SourceForceReturned actor k value]) /\
   source_forceRun n sync commands before after`;;
let SOURCE_FORCE_SLOT_PROGRESS = prove
 (`!n sync actor k before commands value after.
   source_forceSlotRun n sync actor k before commands value after ==>
   source_forceRun n sync commands before after`,
  REWRITE_TAC[SOURCE_FORCE_SLOT_RUN] THEN MESON_TAC[]);;
let SOURCE_FORCE_SLOT_FINAL = prove
 (`!n sync actor k before commands value after rest final.
   source_forceGood before /\ k<n /\ source_forceSlotRun n sync actor k before commands value after /\
   source_forceRun n sync rest after final ==>
   EL k(source_promiseSnapshot n(source_forcePromises final))=value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FORCE_SLOT_RUN] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(CHOOSE_THEN STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `?middle.source_forceRun n sync
    (CONS(SourceForceInvoke actor k)work)before middle /\
    source_forceRun n sync[SourceForceReturned actor k value]middle after` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FORCE_RUN;SOURCE_FORCE_RUN_APPEND;APPEND];ALL_TAC] THEN
  SUBGOAL_THEN `source_forceGood middle` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FORCE_RUN_GOOD];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_FORCE_RUN;SOURCE_FORCE_RETURN_FINAL]);;
let SOURCE_PROMISE_BASE_FIND_RUN = new_definition
 `source_promiseBaseFindRun B n sync actor below name before commands answer after <=>
   (B name=NONE /\ commands=[] /\ answer=NONE /\ after=before) \/
   (?c k j.B name=SOME(c,k,j) /\ (~(c<below) \/ ~(k<n)) /\
    commands=[] /\ answer=NONE /\ after=before) \/
   (?c k j cs Q.B name=SOME(c,k,j) /\ c<below /\ k<n /\
    source_forceSlotRun n sync actor k before commands(cs,Q)after /\
    answer=(if j<LENGTH cs then SOME(EL j cs) else NONE))`;;
let SOURCE_PROMISE_BASE_TABLE_RUN = new_definition
 `source_promiseBaseTableRun B n sync actor below name before commands answer after <=>
   (B name=NONE /\ commands=[] /\ answer=NONE /\ after=before) \/
   (?c k j.B name=SOME(c,k,j) /\ (~(c<below) \/ ~(k<n)) /\
    commands=[] /\ answer=NONE /\ after=before) \/
   (?c k j cs Q.B name=SOME(c,k,j) /\ c<below /\ k<n /\
    source_forceSlotRun n sync actor k before commands(cs,Q)after /\
    answer=source_tableLast name Q)`;;
let SOURCE_PROMISE_BASE_FIND_PROGRESS = prove
 (`!B n sync actor below name before commands answer after.
   source_promiseBaseFindRun B n sync actor below name before commands answer after ==>
   source_forceRun n sync commands before after`,
  REWRITE_TAC[SOURCE_PROMISE_BASE_FIND_RUN] THEN
  MESON_TAC[SOURCE_FORCE_SLOT_PROGRESS;SOURCE_FORCE_RUN]);;
let SOURCE_PROMISE_BASE_TABLE_PROGRESS = prove
 (`!B n sync actor below name before commands answer after.
   source_promiseBaseTableRun B n sync actor below name before commands answer after ==>
   source_forceRun n sync commands before after`,
  REWRITE_TAC[SOURCE_PROMISE_BASE_TABLE_RUN] THEN
  MESON_TAC[SOURCE_FORCE_SLOT_PROGRESS;SOURCE_FORCE_RUN]);;
let SOURCE_PROMISE_BASE_FIND_FINAL = prove
 (`!B n sync actor below name before commands answer after rest final.
   source_forceGood before /\
   source_promiseBaseFindRun B n sync actor below name before commands answer after /\
   source_forceRun n sync rest after final ==>
   source_frozenBaseFind(SourceFrozenBase B(source_promiseSnapshot n(source_forcePromises final))below)name=answer`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_BASE_FIND_RUN] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[SOURCE_FROZEN_BASE_FIND;SOURCE_PROMISE_SNAPSHOT;LENGTH_LIST_OF_SEQ] THEN
  TRY(ASM_MESON_TAC[]) THEN
  SUBGOAL_THEN `EL k(source_promiseSnapshot n(source_forcePromises final))=(cs,Q)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FORCE_SLOT_FINAL];ALL_TAC] THEN
  UNDISCH_TAC `EL k(source_promiseSnapshot n(source_forcePromises final))=(cs,Q)` THEN
  REWRITE_TAC[SOURCE_PROMISE_SNAPSHOT] THEN DISCH_TAC THEN ASM_REWRITE_TAC[]);;
let SOURCE_PROMISE_BASE_TABLE_FINAL = prove
 (`!B n sync actor below name before commands answer after rest final.
   source_forceGood before /\
   source_promiseBaseTableRun B n sync actor below name before commands answer after /\
   source_forceRun n sync rest after final ==>
   source_frozenBaseTable(SourceFrozenBase B(source_promiseSnapshot n(source_forcePromises final))below)name=answer`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_BASE_TABLE_RUN] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[SOURCE_FROZEN_BASE_TABLE;SOURCE_PROMISE_SNAPSHOT;LENGTH_LIST_OF_SEQ] THEN
  TRY(ASM_MESON_TAC[]) THEN
  SUBGOAL_THEN `EL k(source_promiseSnapshot n(source_forcePromises final))=(cs,Q)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FORCE_SLOT_FINAL];ALL_TAC] THEN
  UNDISCH_TAC `EL k(source_promiseSnapshot n(source_forcePromises final))=(cs,Q)` THEN
  REWRITE_TAC[SOURCE_PROMISE_SNAPSHOT] THEN DISCH_TAC THEN ASM_REWRITE_TAC[]);;
let SOURCE_PROMISE_TICK_PUBLICATION_VIEW = prove
 (`!before actor after event.source_promiseGood before /\
   source_promiseTick actor before=SOME(after,event) ==>
   !index.source_promiseRead after index=
    (match event with SourcePromiseSilent -> source_promiseRead before index
     | SourcePromiseIgnored k value -> source_promiseRead before index
     | SourcePromisePublished k value -> if index=k then
       source_pubResolve(source_promiseRead before k)
        (match value with NONE -> ([],[]) | SOME stored -> stored)
       else source_promiseRead before index)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_TICK] THEN
  STRUCT_CASES_TAC(ISPEC `source_promiseThreads before actor`(cases "source_promise_phase")) THEN
  REWRITE_TAC[distinctness "option"] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[injectivity "option";PAIR_EQ] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_PROMISE_READ;SOURCE_PROMISE_UPDATE;SOURCE_PROMISE_CHANGE;
   SOURCE_PROMISE_CELLS;SOURCE_PROMISE_REPLACE;SOURCE_PUB_RESOLVE] THEN
  X_GEN_TAC `index:num` THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  ASM_MESON_TAC[SOURCE_PROMISE_GOOD;distinctness "option"]);;
let SOURCE_PROMISE_INVOKE_PUBLICATION_VIEW = prove
 (`!before actor k value after.source_promiseInvoke actor k value before=SOME after ==>
   source_promiseRead after=source_promiseRead before`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_INVOKE] THEN
  COND_CASES_TAC THEN REWRITE_TAC[distinctness "option";injectivity "option"] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[FUN_EQ_THM;SOURCE_PROMISE_READ;SOURCE_PROMISE_UPDATE;
    SOURCE_PROMISE_CHANGE;SOURCE_PROMISE_CELLS]);;
let source_actual_promise_base_reads_theorems=[
 "SOURCE_FORCE_SLOT_PROGRESS",SOURCE_FORCE_SLOT_PROGRESS;
 "SOURCE_FORCE_SLOT_FINAL",SOURCE_FORCE_SLOT_FINAL;
 "SOURCE_PROMISE_BASE_FIND_PROGRESS",SOURCE_PROMISE_BASE_FIND_PROGRESS;
 "SOURCE_PROMISE_BASE_TABLE_PROGRESS",SOURCE_PROMISE_BASE_TABLE_PROGRESS;
 "SOURCE_PROMISE_BASE_FIND_FINAL",SOURCE_PROMISE_BASE_FIND_FINAL;
 "SOURCE_PROMISE_BASE_TABLE_FINAL",SOURCE_PROMISE_BASE_TABLE_FINAL;
 "SOURCE_PROMISE_TICK_PUBLICATION_VIEW",SOURCE_PROMISE_TICK_PUBLICATION_VIEW;
 "SOURCE_PROMISE_INVOKE_PUBLICATION_VIEW",SOURCE_PROMISE_INVOKE_PUBLICATION_VIEW];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL PROMISE BASE READS VERIFIED] %s\n%!" name)source_actual_promise_base_reads_theorems;;
