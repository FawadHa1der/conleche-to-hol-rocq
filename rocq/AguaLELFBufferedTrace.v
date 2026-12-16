(** The buffered trace begins with the ten instructions that call the
    checker. The preceding input and mapping replies stay in Reached.
    A real drive to a suitable foreign RET can be spliced into this same
    execution. The last theorem uses two existing RET opcodes instead
    and says nothing about external effects. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import
  X64OutputBytes X64OutputLiterals X64OutputReason X64OutputReturn
  X64MainReturnFrame X64OutputServiceRet AguaLPhysicalLayout AguaLGenLea
  AguaLStatementContract AguaLAbortClass AguaLELFReturnTrace AguaLELFBufferedSource.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64ELFMapping X64ELFMainCall X64NumericExecution
  X64CallerExecution X64PrintGuard X64MainMoves X64MainTail X64MainCalleeSaves
  X64OutputSteps X64OutputService X64OutputServiceModel X64PLTDispatch X64MainReadNop
  X64MainJointWitness X64MainRegionFrame X64MainEntryMemory X64MainBufferedABI
  X64MainBufferedEntry X64MainStreamUpper X64MainEntryUpper X64MainSavedEntry
  AguaLELFMainCall AguaLELFWholeImage AguaLCheckerImage AguaLDriverPhaseHeap
  AguaLSourceOutput AguaLELFSourceOutput AguaLELFPrintRequest AguaLELFPrintBytes AguaLELFMainReturn
  AguaLELFJointImage AguaLELFBufferedExecution AguaLELFBufferedProtected
  AguaLELFBufferedGuard AguaLELFBufferedRequest AguaLELFBufferedExit
  X64MainLoop X64MainReadBytes AguaLELFLoadedSource AguaLELFBufferedOutput.
Import
  X64OutputBytes X64OutputLiterals X64OutputReason X64OutputReturn
  X64MainReturnFrame X64OutputServiceRet AguaLPhysicalLayout AguaLGenLea
  AguaLStatementContract AguaLAbortClass AguaLELFReturnTrace AguaLELFBufferedSource.
Import ListNotations X64Words X64 X64ExecutionBound X64ELFMapping X64ELFMainCall X64NumericExecution
  X64CallerExecution X64PrintGuard X64MainMoves X64MainTail X64MainCalleeSaves
  X64OutputSteps X64OutputService X64OutputServiceModel X64PLTDispatch X64MainReadNop
  X64MainJointWitness X64MainRegionFrame X64MainEntryMemory X64MainBufferedABI
  X64MainBufferedEntry X64MainStreamUpper X64MainEntryUpper X64MainSavedEntry
  AguaLELFMainCall AguaLELFWholeImage AguaLCheckerImage AguaLDriverPhaseHeap
  AguaLSourceOutput AguaLELFSourceOutput AguaLELFPrintRequest AguaLELFPrintBytes AguaLELFMainReturn
  AguaLELFJointImage AguaLELFBufferedExecution AguaLELFBufferedProtected
  AguaLELFBufferedGuard AguaLELFBufferedRequest AguaLELFBufferedExit.
Import X64MainLoop X64MainReadBytes AguaLELFLoadedSource.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFBufferedTrace.

Local Opaque W U checkerText filePins jointFile saveCaller sourceLine statusOf
  readExecute numericExecute demoStack rows reason tag.

Definition acceptBytes : list Z := [97;99;99;101;112;116;10].

Lemma accept_bytes l : lineBytes l = acceptBytes <-> l = Accept.
Proof.
  destruct l as [| |v|e].
  - split; discriminate.
  - split; intros; reflexivity.
  - cbn [lineBytes]. destruct (X64Words.eqb v (W 1)); split; discriminate.
  - cbn [lineBytes]. destruct (nth_error rows (reason (errorCode e))) as [row|].
    + unfold AguaLELFPrintBytes.prefix.
      destruct (tag (errorCode e) =? 2), (tag (errorCode e) =? 1); split; discriminate.
    + split; discriminate.
Qed.

Local Opaque lineBytes.

(** Keep every checkpoint, including the separate modeled service result,
    from AlignedRun. Bind the continuation to these same witnesses. *)
Definition AtDispatch f value sp mode path desc input d bits rs target pins
    caller tail entry steps final rest next branch n out last l :=
    let first := State caller (site 4194304 1498871) in
    let called := dispatched value (machine branch) out in
    Reached f 4194304 value sp mode path desc input d bits caller tail entry /\
    U (regs entry R8) = Z.of_nat (allocBase 4194304 input) /\
    U (regs entry R8) mod 4096 = 0 /\ regs entry R9 = W regionSize /\
    BufferedABI 4194304 sp input pins checkerText entry /\
    CallerWords sp rs target (dmem entry) /\
    AguaLELFBufferedExecution.Returned 4194304 sp input pins caller tail entry /\
    drive readExecute 10 first tail = Some (State entry (startPC 4194304),tail) /\
    drive numericExecute steps (State entry (startPC 4194304)) tail = Some (final,rest) /\
    drive readExecute (10+steps) first tail = Some (final,rest) /\
    Protected f 4194304 value sp input pins (dmem d) rs entry final /\
    drive readExecute (10+steps+10) first tail = Some (State next (printPC 4194304),rest) /\
    Nonvolatile rs next /\
    drive readExecute (10+steps+(10+5)) first tail = Some (branch,skip (skip rest)) /\
    Branched f 4194304 value sp input pins (dmem d) entry final branch /\
    (n <= 25)%nat /\
    drive readExecute (10+steps+(10+5)+n) first tail = Some (out,last) /\
    drive readExecute (10+steps+(10+5)+n+1) first tail = Some (called,last) /\
    Request f value sp entry input pins final branch out l /\
    (AcceptRequest out -> Agreement input pins) /\
    Exit input pins final branch called target l /\
    (exists resumed m result remaining, model value called (lineBytes l) resumed /\
      (m <= 4)%nat /\ drive readExecute m resumed last = Some (State result target,remaining) /\
      regs result RAX = W (statusOf l) /\ ReturnedCode input pins final result).

(** This is an equivalence for the requested bytes. An implementation
    that writes them to an output stream still needs a separate proof. *)
Definition Verdict (value : Z -> word) input pins final out called l result :=
  let ok := U (regs result RAX) = 0 in
  ReturnedCode input pins final result /\
  (ok <-> AcceptRequest out) /\
  (ok <-> lineBytes l = acceptBytes) /\
  (ok -> Agreement input pins) /\
  (value 2642560 <> value 2642472 ->
    forall xs, Invocation value called xs -> (ok <-> xs = acceptBytes)).

Lemma verdict f value sp entry input pins final branch out l result :
  Request f value sp entry input pins final branch out l ->
  (AcceptRequest out -> Agreement input pins) ->
  ReturnedCode input pins final result ->
  Verdict value input pins final out (dispatched value (machine branch) out) l result.
Proof.
  intros (Observe & _ & _ & Payload & _) Agree Code.
  assert (Zero : U (regs result RAX) = 0 <-> AcceptRequest out).
  { exact (iff_trans (proj1 Code) (iff_sym (proj1 (proj2 Observe)))). }
  assert (Bytes : U (regs result RAX) = 0 <-> lineBytes l = acceptBytes).
  { pose proof (accept_pointer _ _ _ (proj2 (proj2 (proj2 (proj1 Observe))))) as Ptr.
    exact (iff_trans Zero (iff_trans Ptr (iff_sym (accept_bytes l)))). }
  split; [exact Code|]. split; [exact Zero|]. split; [exact Bytes|].
  split; [intro Accepted; exact (Agree (proj1 Zero Accepted))|].
  intros Diff xs Arg.
  rewrite (X64OutputServiceModel.unique _ _ _ _ Diff Arg Payload). exact Bytes.
Qed.

Definition Finished value sp input pins target first tail count called final out l stop left :=
  exists resumed m result remaining,
    OneRet stop resumed /\ Restores 4194304 called resumed /\
    (m <= 4)%nat /\
    drive readExecute 1 stop left = Some (resumed,left) /\
    drive readExecute m resumed left = Some (State result target,remaining) /\
    drive readExecute (count+(1+m)) first tail = Some (State result target,remaining) /\
    regs result RSP = AguaLPhysicalLayout.address (sp+392)%nat /\
    U (regs result RSP) = Z.of_nat sp + 392 /\
    dmem result = dmem (machine resumed) /\
    regs result RAX = W (statusOf l) /\
    Verdict value input pins final out called l result.

Lemma returned f value sp mode path desc input d bits rs target pins
    caller tail entry steps final rest next branch n out last l :
  StackTop sp ->
  AtDispatch f value sp mode path desc input d bits rs target pins
    caller tail entry steps final rest next branch n out last l ->
  let first := State caller (site 4194304 1498871) in
  let called := dispatched value (machine branch) out in
  forall k stop left,
    drive readExecute k called last = Some (stop,left) -> BeforeRet called stop ->
    Finished value sp input pins target first tail (10+steps+(10+5)+n+1+k)
      called final out l stop left.
Proof.
  intros Top Trace first called k stop left Body Pre.
  unfold AtDispatch in Trace. cbv zeta in Trace.
  destruct Trace as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    _ & Select & _ & _ & Jump & RequestAt & Agree & Finish & _).
  destruct Select as (_ & _ & _ & _ & SP & _).
  destruct (proj2 Finish stop Pre) as (resumed & Ret & Frame & EndRun).
  destruct (EndRun left) as (m & result & remaining & Limit & Pop & Back & Full &
    Status & Stack & Mem & Code).
  assert (EndStack : regs result RSP = AguaLPhysicalLayout.address (sp+392)%nat).
  { rewrite Stack, SP. unfold AguaLPhysicalLayout.address. rewrite !AguaLGenLea.W_add_W. apply (f_equal W). lia. }
  exists resumed,m,result,remaining.
  split; [exact Ret|]. split; [exact Frame|]. split; [exact Limit|].
  split; [exact Pop|]. split; [exact Back|]. split.
  - exact (drive_more _ _ _ _ _ _ _ _ _
      (drive_more _ _ _ _ _ _ _ _ _ Jump Body) Full).
  - split; [exact EndStack|]. split.
    + rewrite EndStack, (@AguaLPhysicalLayout.address_value (sp+392)%nat Top), Nat2Z.inj_add. reflexivity.
    + split; [exact Mem|]. split; [exact Status|].
      exact (verdict _ _ _ _ _ _ _ _ _ _ _ RequestAt Agree Code).
Qed.

Definition Continuous f value sp mode path desc input d bits rs target pins :=
  exists caller tail entry steps final rest next branch n out last l,
    let first := State caller (site 4194304 1498871) in
    let called := dispatched value (machine branch) out in
    AtDispatch f value sp mode path desc input d bits rs target pins
      caller tail entry steps final rest next branch n out last l /\
    forall k stop left,
      drive readExecute k called last = Some (stop,left) -> BeforeRet called stop ->
      Finished value sp input pins target first tail (10+steps+(10+5)+n+1+k)
        called final out l stop left.

Theorem from_image f value sp mode path desc input d bits rs target :
  Image f -> FileRanges f -> Reserve 4194304 sp input -> StackTop sp -> jobs mode < 2 ->
  CallerWords sp rs target (dmem d) ->
  Continuous f value sp mode path desc input d bits rs target (filePins f).
Proof.
  intros File Ranges Room Top Few Saved.
  destruct (AguaLELFBufferedSource.from_image f value sp mode path desc input d bits rs target
    File Ranges Room Top Few Saved)
    as (caller & tail & entry & steps & final & rest & next & branch & n & out & last & l & Trace).
  exists caller,tail,entry,steps,final,rest,next,branch,n,out,last,l.
  split; [exact Trace|].
  exact (returned f value sp mode path desc input d bits rs target (filePins f)
    caller tail entry steps final rest next branch n out last l Top Trace).
Qed.

(** Redirect only the two output slots to RETs in the linked image.
    The foreign prefix then takes zero instructions. *)
Lemma at_stub f other sp entry input pins final branch out l rs target :
  CallerWords sp rs target (dmem entry) ->
  Request f (stubs other) sp entry input pins final branch out l ->
  let called := dispatched (stubs other) (machine branch) out in
  BeforeRet called called.
Proof.
  intros [_ IncomingAt] (_ & _ & [ret Saved] & _ & _ & _ & Recover) called.
  set (resumed := State (retData (machine called)) ret).
  assert (Frame : Restores 4194304 called resumed).
  { split; [exact Saved|]. split; [reflexivity|]. split; intros; reflexivity. }
  pose proof (Recover target resumed IncomingAt Frame) as Ready.
  split.
  - exact (stub_opcode other (machine branch) out (proj1 (proj2 (proj2 Ready)))).
  - split; [reflexivity|]. split; intros; reflexivity.
Qed.

Definition Redirected f other sp mode path desc input d bits rs target pins :=
  let value := stubs other in
  value 2642560 <> value 2642472 /\
  exists caller tail entry steps final rest next branch n out last l,
    let first := State caller (site 4194304 1498871) in
    let called := dispatched value (machine branch) out in
    AtDispatch f value sp mode path desc input d bits rs target pins
      caller tail entry steps final rest next branch n out last l /\
    BeforeRet called called /\
    Finished value sp input pins target first tail (10+steps+(10+5)+n+1)
      called final out l called last.

Lemma layout input :
  amount input <= 35184368670344 -> Reserve 4194304 demoStack input /\ StackTop demoStack.
Proof.
  intro Size. split.
  - split; [exact (proj1 demo_bounds)|].
    rewrite demo_address. pose proof (placed_bounds 4194304 input).
    unfold regionSize in *. split; lia.
  - unfold StackTop, wordModulus. rewrite Nat2Z.inj_add, demo_address. lia.
Qed.

Theorem redirected f other path desc input d bits rs target :
  Z.of_nat (List.length input) <= 35184368670344 ->
  Redirected (jointFile (octet f)) other demoStack (W 0) path desc input
    (saveCaller demoStack rs target d) bits rs target (filePins f).
Proof.
  intro Size. destruct (layout input Size) as [Room Top].
  destruct (AguaLELFBufferedSource.original f (stubs other) demoStack (W 0)
    path desc input d bits rs target Room Top default_jobs)
    as (caller & tail & entry & steps & final & rest & next & branch & n & out & last & l & Trace).
  split; [exact (stubs_distinct other)|].
  exists caller,tail,entry,steps,final,rest,next,branch,n,out,last,l.
  split; [exact Trace|].
  pose proof (returned (jointFile (octet f)) (stubs other) demoStack (W 0) path desc input
    (saveCaller demoStack rs target d) bits rs target (filePins f)
    caller tail entry steps final rest next branch n out last l Top Trace) as Run.
  cbv zeta in Trace.
  destruct Trace as (_ & _ & _ & _ & _ & Saved & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    _ & _ & _ & RequestAt & _).
  pose proof (at_stub _ _ _ _ _ _ _ _ _ _ _ _ Saved RequestAt) as Here.
  split; [exact Here|].
  pose proof (Run 0%nat (dispatched (stubs other) (machine branch) out) last eq_refl Here) as Done.
  rewrite Nat.add_0_r in Done. exact Done.
Qed.

End AguaLELFBufferedTrace.
Print Assumptions AguaLELFBufferedTrace.accept_bytes AguaLELFBufferedTrace.verdict
  AguaLELFBufferedTrace.returned AguaLELFBufferedTrace.from_image
  AguaLELFBufferedTrace.at_stub AguaLELFBufferedTrace.layout AguaLELFBufferedTrace.redirected.
