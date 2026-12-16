(** The same run selects, loads and passes the source message to the
    address in the corresponding ELF import slot. This reaches dispatch,
    without identifying the implementation provided by the resolver. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64CallHoare
  X64ELFMainCall X64ELFMapping X64PrintGuard X64OutputSteps X64OutputBytes X64OutputPaths
  X64OutputReturn X64CallerExecution X64CallerBytes X64OutputData
  X64PLTImage X64PLTExecution X64PLTDispatch X64PLTSymbols
  AguaLELFMainCall AguaLELFCallerStack AguaLELFCallerReady AguaLELFChecker
  AguaLELFWholeImage AguaLELFPLT AguaLCheckerImage AguaLNumericChecker
  AguaLProcessStatus AguaLPendingDriver AguaLDriverPhaseHeap AguaLSourceOutput
  AguaLELFSourceOutput AguaLPrintedArgs.
Import X64Words X64 X64ExecutionBound X64CallHoare
  X64ELFMainCall X64ELFMapping X64PrintGuard X64OutputSteps X64OutputBytes X64OutputPaths
  X64OutputReturn X64CallerExecution X64CallerBytes X64OutputData
  X64PLTImage X64PLTExecution X64PLTDispatch X64PLTSymbols
  AguaLELFMainCall AguaLELFCallerStack AguaLELFCallerReady AguaLELFChecker
  AguaLELFWholeImage AguaLELFPLT AguaLCheckerImage AguaLNumericChecker
  AguaLProcessStatus AguaLPendingDriver AguaLDriverPhaseHeap AguaLSourceOutput
  AguaLELFSourceOutput AguaLPrintedArgs.
Open Scope Z_scope.
Unset Implicit Arguments.
From ConLeche Require Import X64OutputBoundary X64MainReturnFrame AguaLPhysicalLayout.
Import X64OutputBoundary X64MainReturnFrame AguaLPhysicalLayout.
Module AguaLELFPrintRequest.

Definition putsLine l :=
  match l with Exhausted | Accept => true | Plain _ | Failure _ => false end.

Local Lemma different : site 4194304 2633456 <> site 4194304 2633632.
Proof. intro H. apply (f_equal U) in H. unfold site in H. rewrite !U_W in H. discriminate H. Qed.

(** The nine instructions before CALL do not modify memory. The
    checker return word is disjoint from main's own return word. *)
Lemma incoming_call f b value base size ip sp input mode rs d target :
  Z.of_nat (sp+392) < wordModulus ->
  let start := caller f b value base size ip sp input mode rs d in
  let before := mainEntry f b value base size ip sp input mode rs d in
  Incoming sp (dmem start) target ->
  Incoming sp (dmem (callState before (returnPC b))) target.
Proof.
  intros Top start before Old.
  assert (Stored : dmem (callState before (returnPC b)) =
      store 8 (dmem start) (address sp) (U (returnPC b))).
  { unfold before. rewrite (same_stack f b value base size ip sp input mode rs d).
    unfold callerPrior,callState. rewrite call_slot. reflexivity. }
  rewrite Stored. exact (store_below sp (dmem start) sp (returnPC b) target Top ltac:(lia) Old).
Qed.

Local Opaque heapBase heapSize stackPointer checkerText filePins W U site
  pltExecute caller mainEntry.

Lemma import_kind d out l :
  CallFor 4194304 d out l -> pc out = site 4194304 (stub d) ->
  usesPuts d = putsLine l.
Proof.
  intros Sent PC.
  assert (Target : pc out = site 4194304 (if putsLine l then 2633632 else 2633456)).
  { destruct l; [exact (proj1 Sent)|exact (proj1 Sent)|
      exact (proj1 (proj1 Sent))|exact (proj1 (proj1 Sent))]. }
  rewrite PC in Target. unfold stub in Target.
  destruct (usesPuts d), (putsLine l); try reflexivity.
  - exact (False_rect _ (different (eq_sym Target))).
  - exact (False_rect _ (different Target)).
Qed.

Definition Image f :=
  GuardFile f checkerText /\ FileAt f 1494775 selectText /\ FileAt f 1494933 serialText /\
  FileAt f 1495731 outputText /\ PLTFile f /\ SymbolFile f /\ DataFile f.

Definition Requested image value branch out l :=
  let called := dispatched value (machine branch) out in
  CallStrings (machine called) l /\
  Tables image /\ Versions image /\
  ImportAt image (slot (machine branch)) (if putsLine l then 29 else 17)
    (if putsLine l then 25%nat else 14%nat) (if putsLine l then putsName else printfName) /\
  load 8 (dmem (machine out)) (site 4194304 (slot (machine branch))) =
    Some (U (pc called)).

Definition SourceResult input pins initial final branch out l :=
  CheckerReturn 4194304 heapBase heapSize inputBase (pinPointer 4194304) stackPointer
    input pins initial (returnPC 4194304) final /\
  Corresponds input pins 4194304 (machine final) (machine branch) out l /\
  (AcceptRequest out <-> regs (machine final) RDX <> W 1 /\ CompletedPending input pins) /\
  (pc branch = W (1499863 + 4194304) <-> AcceptRequest out).

Definition Run image value input mode rs d
    (P : data -> state -> state -> state -> line -> Prop) :=
  let start := caller image 4194304 value heapBase heapSize inputBase stackPointer input mode rs d in
  let first := State start (site 4194304 1498871) in
  let before := mainEntry image 4194304 value heapBase heapSize inputBase stackPointer input mode rs d in
  let initial := callState before (returnPC 4194304) in
  exists bound, forall bits, exists steps final rest branch n out last l,
    let called := dispatched value (machine branch) out in
    (steps <= bound)%nat /\ (n <= 25)%nat /\
    drive pltExecute 10 first bits = Some (State initial (startPC 4194304),bits) /\
    drive pltExecute (9+Datatypes.S steps) first bits = Some (final,rest) /\
    drive pltExecute (9+(Datatypes.S steps+10+5)) first bits =
      Some (branch,skip (skip rest)) /\
    drive pltExecute (9+(Datatypes.S steps+10+5+n)) first bits = Some (out,last) /\
    drive pltExecute (9+(Datatypes.S steps+10+5+n)+1) first bits = Some (called,last) /\
    SourceResult input (filePins image) initial final branch out l /\
    Requested image value branch out l /\
    P initial final branch out l /\
    (forall resumed target, Incoming stackPointer (dmem start) target ->
      Restores 4194304 called resumed -> LibraryReturn 4194304 called resumed target) /\
    (forall resumed target choices,
      LibraryReturn 4194304 called resumed target ->
      exists m e tail, (m <= 4)%nat /\
        drive pltExecute m resumed choices = Some (State e target,tail) /\
        regs e RAX = W (statusOf l) /\
        regs e RSP = add (add (regs (machine branch) RSP) (W 8)) (W 8) /\
        dmem e = dmem (machine resumed)).

Theorem request image value input mode rs d
    (P : data -> state -> state -> state -> line -> Prop) :
  Image image -> Z.of_nat (List.length input) <= 64110976827376 -> jobs mode < 2 ->
  (forall initial final branch out l,
    SourceResult input (filePins image) initial final branch out l ->
    P initial final branch out l) ->
  Run image value input mode rs d P.
Proof.
  intros (File & Select & Serial & Slice & PLT & Names & DataOK) Space Few Extra.
  pose proof (caller_dispatch image value input mode rs d File Select Serial Slice PLT Space Few)
    as Trace.
  unfold DispatchExecution in Trace. cbv beta zeta in Trace.
  destruct Trace as [bound All].
  cbv beta delta [Run]. intros start first before initial.
  exists bound. intro bits.
  destruct (All bits) as (steps & final & rest & branch & n & out & last & Limit & Cost &
    Entry & Check & Reach & Send & Jump & Taken & Return & _ & _ & Arg1 & Arg2 & _ &
    Prior & After & OutputOK & Loaded & PC & _ & SP & _ & Frame & Resume).
  pose proof (checker_reply _ _ _ _ _ _ _ _ _ _ _ Return) as Reply.
  destruct (classify_call _ _ _ _ _ _ _ _ _ Reply Arg1 Arg2 OutputOK) as [l Result].
  pose proof (request_iff _ _ _ _ _ _ Result) as Accepted.
  assert (Agrees : pc branch = W (1499863+4194304) <-> AcceptRequest out).
  { split.
    - intro Guard. exact (proj2 Accepted (proj1 Taken Guard)).
    - intro Arg. exact (proj2 Taken (proj1 Accepted Arg)). }
  assert (Seen : SourceResult input (filePins image) initial final branch out l)
    by exact (conj Return (conj Result (conj Accepted Agrees))).
  exists steps,final,rest,branch,n,out,last,l. cbv beta zeta.
  split; [exact Limit|]. split; [exact Cost|]. split; [exact Entry|].
  split; [exact Check|]. split; [exact Reach|]. split; [exact Send|]. split; [exact Jump|].
  split; [exact Seen|]. split.
  - split; [exact (read_arguments _ _ _ _ _ _ _ _ DataOK Prior After Result)|].
    pose proof (dispatch_import image checkerText 4194304 value (machine branch) out
      (checker_slices_at _ _ File) Names Loaded) as Imports.
    rewrite (import_kind _ _ _ (proj2 (proj2 (proj2 Result))) PC) in Imports.
    exact Imports.
  - split; [exact (Extra _ _ _ _ _ Seen)|].
    split.
    + intros resumed target Old Restored.
      assert (Top : Z.of_nat (stackPointer+392) < wordModulus).
      { rewrite Nat2Z.inj_add,stack_address. unfold wordModulus. lia. }
      pose proof (incoming_call image 4194304 value heapBase heapSize inputBase
        stackPointer input mode rs d target Top Old) as Original.
      exact (restore_return 4194304 stackPointer (dmem initial) (machine branch) out
        (dispatched value (machine branch) out) resumed target Frame Original eq_refl SP
        (output_loaded _ _ _ After Slice) Restored).
    + rewrite (proj1 (proj2 (proj2 Result))) in Resume. exact Resume.
Qed.

Theorem sequential image value input mode rs d :
  Image image -> Z.of_nat (List.length input) <= 64110976827376 -> jobs mode < 2 ->
  Run image value input mode rs d
    (fun _ final _ _ l => regs (machine final) RDX <> W 1 ->
      l = sourceLine input (filePins image)).
Proof.
  intros File Space Few. refine (request _ _ _ _ _ _ _ File Space Few _).
  intros initial final branch out l [_ [Result _]] Live.
  exact (live_result _ _ _ _ _ _ _ Result Live).
Qed.

End AguaLELFPrintRequest.
Print Assumptions AguaLELFPrintRequest.sequential.
