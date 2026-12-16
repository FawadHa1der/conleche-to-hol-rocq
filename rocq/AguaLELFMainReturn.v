(** At the signed job-count load, with the main return address already
    installed. The only execution outside pltExecute is an explicit
    service transition. The service never receives an L result or
    verdict. Its output and the integer main returns are observable. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ELFMapping X64ELFMainCall
  X64ExecutionBound X64CallHoare X64CallerExecution X64OutputSteps X64OutputReason X64PrintGuard AguaLStatementContract
  X64PLTExecution X64PLTDispatch X64MainReturnFrame X64OutputService X64OutputServiceModel
  AguaLELFCallerReady AguaLELFChecker AguaLELFWholeImage AguaLELFPending
  AguaLDriverPhases AguaLDriverPhaseHeap AguaLProcessStatus AguaLPendingDriver
  AguaLSourceOutput AguaLELFPrintRequest AguaLELFRequestImage
  AguaLELFCallerWord AguaLELFPrintBytes.
Import X64Words X64 X64ELFMapping X64ELFMainCall X64ExecutionBound X64CallHoare
  X64CallerExecution X64OutputSteps X64OutputReason X64PrintGuard AguaLStatementContract X64PLTExecution X64PLTDispatch
  X64MainReturnFrame X64OutputService X64OutputServiceModel AguaLELFCallerReady AguaLELFChecker
  AguaLELFWholeImage AguaLELFPending AguaLDriverPhases AguaLDriverPhaseHeap
  AguaLProcessStatus AguaLPendingDriver AguaLSourceOutput AguaLELFPrintRequest
  AguaLELFRequestImage AguaLELFCallerWord AguaLELFPrintBytes.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFMainReturn.

Definition entry f value input mode rs d target :=
  State (startData f value input mode rs d target) (site 4194304 1498871).
Definition atChecker f value input mode rs d target :=
  callState (mainEntry (linked (octet f)) 4194304 value heapBase heapSize
    inputBase stackPointer input mode rs (place stackPointer target d)) (returnPC 4194304).

Lemma status_word l : U (W (statusOf l)) = statusOf l.
Proof.
  rewrite U_W. apply Z.mod_small. unfold wordModulus.
  destruct l as [| |v|e]; cbn [statusOf]; try lia.
  destruct (tag (AguaLStatementContract.errorCode e) =? 2),
    (tag (AguaLStatementContract.errorCode e) =? 1); lia.
Qed.

Definition ReturnedCode input pins final result :=
  let code := U (regs result RAX) in
  (code = 0 <-> regs (machine final) RDX <> W 1 /\ CompletedPending input pins) /\
  (code = 1 <-> Cause input pins (machine final) 1) /\
  (code = 2 <-> Cause input pins (machine final) 2) /\
  (code = 3 <-> Other input pins (machine final)).

Local Opaque heapBase heapSize stackPointer filePins linked mainEntry pltExecute
  sourceLine statusOf W U.
Lemma status_source input pins initial final branch out l result :
  SourceResult input pins initial final branch out l ->
  regs result RAX = W (statusOf l) ->
  ReturnedCode input pins final result.
Proof.
  intros [Return [[_ [_ [Status _]]] _]] Value.
  unfold ReturnedCode. cbv zeta. rewrite Value,status_word,<- Status.
  exact (exact_status _ _ _ _ _ _
    (phase_observation _ _ _ _ _ _ _ _ _ _ _ Return)
    (checker_reply _ _ _ _ _ _ _ _ _ _ _ Return)
    (verdict _ _ _ _ _ _ _ _ _ _ _ Return)).
Qed.

(** Both legs of the same trace use the byte decoder. The bound
    excludes work by the external library. The second choice stream
    can be arbitrary even if the external action consumed some bits. *)
Definition Completed f value input mode rs d target (act : Service) :=
  let first := entry f value input mode rs d target in
  let initial := atChecker f value input mode rs d target in
  exists bound, forall bits, exists steps final rest branch out n l last,
    let called := dispatched value (machine branch) out in
    (steps <= bound)%nat /\ (n <= 25)%nat /\
    drive pltExecute 10 first bits = Some (State initial (startPC 4194304),bits) /\
    drive pltExecute (9+Datatypes.S steps) first bits = Some (final,rest) /\
    drive pltExecute (9+(Datatypes.S steps+10+5)) first bits =
      Some (branch,X64PrintGuard.skip (X64PrintGuard.skip rest)) /\
    drive pltExecute (9+(Datatypes.S steps+10+5+n)) first bits = Some (out,last) /\
    drive pltExecute (9+(Datatypes.S steps+10+5+n)+1) first bits =
      Some (called,last) /\
    SourceResult input (filePins f) initial final branch out l /\
    Requested (linked (octet f)) value branch out l /\
    Invocation value called (lineBytes l) /\
    (exists payload resumed, act called payload resumed) /\
    (forall payload resumed, act called payload resumed ->
      payload = lineBytes l /\
      (regs (machine final) RDX <> W 1 ->
        payload = lineBytes (sourceLine input (filePins f))) /\
      forall choices, exists m result tail,
        (m <= 4)%nat /\
        drive pltExecute m resumed choices = Some (State result target,tail) /\
        regs result RAX = W (statusOf l) /\
        regs result RSP = add (add (regs (machine branch) RSP) (W 8)) (W 8) /\
        dmem result = dmem (machine resumed) /\
        ReturnedCode input (filePins f) final result).

Theorem sequential_return f value input mode rs d target act :
  Z.of_nat (List.length input) <= 64110976827376 -> jobs mode < 2 ->
  Serves (entry f value input mode rs d target) value act ->
  Completed f value input mode rs d target act.
Proof.
  intros Space Few External.
  pose proof (sequential_file f value input mode rs (place stackPointer target d)
    Space Few) as Run.
  unfold AguaLELFPrintRequest.Run in Run. cbv beta zeta in Run.
  destruct Run as [bound All]. unfold Completed. cbv beta zeta.
  exists bound. intro bits.
  destruct (All bits) as (steps & final & rest & branch & n & out & last & l &
    Limit & Cost & Enter & Check & Reach & Send & Jump &
    Source & Asked & Live & Recover & Finish).
  destruct (delivered _ _ _ _ _ _ _ _ _ (proj1 (linked_image (octet f))) Source Asked)
    as [Saved Invoke].
  destruct (External _ bits _ _ _ Jump Saved Invoke) as [Returns ServiceOK].
  rewrite (linked_pins f) in Source.
  exists steps,final,rest,branch,out,n,l,last.
  split; [exact Limit|]. split; [exact Cost|].
  split; [exact Enter|]. split; [exact Check|]. split; [exact Reach|].
  split; [exact Send|]. split; [exact Jump|].
  split; [exact Source|]. split; [exact Asked|]. split; [exact Invoke|].
  split; [exact Returns|].
  intros payload resumed Act.
  destruct (ServiceOK payload resumed Act) as [Output Frame].
  split; [exact Output|]. split.
  - intro Available. exact (eq_trans Output (f_equal lineBytes (Live Available))).
  - intro choices.
    pose proof (start_word f value input mode rs d target Space) as IncomingWord.
    destruct (Finish resumed target choices (Recover resumed target IncomingWord Frame))
      as (m & result & tail & Bound & Tail & Exit & Stack & Preserved).
    exists m,result,tail. split; [exact Bound|]. split; [exact Tail|].
    split; [exact Exit|]. split; [exact Stack|]. split; [exact Preserved|].
    exact (status_source _ _ _ _ _ _ _ _ Source Exit).
Qed.

(** The contract has a machine-only model for every pair of distinct
    resolved output addresses. This instantiation witnesses successful
    output, without identifying it with a particular Linux library. *)
Corollary sequential_model f (value : Z -> word) input mode rs d target :
  Z.of_nat (List.length input) <= 64110976827376 -> jobs mode < 2 ->
  value 2642560 <> value 2642472 ->
  Completed f value input mode rs d target (model value).
Proof.
  intros Space Few Distinct.
  apply sequential_return; [exact Space|exact Few|]. apply model_serves. exact Distinct.
Qed.

End AguaLELFMainReturn.
Print Assumptions
  AguaLELFCallerWord.start_word
  AguaLELFMainReturn.sequential_model
  AguaLELFMainReturn.sequential_return
  AguaLELFPrintBytes.delivered.
