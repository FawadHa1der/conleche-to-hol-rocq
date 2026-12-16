(** Reuse the same x64 execution for the library return. The body
    theorem leaves only the work up to the foreign RET external.

    The separate control-flow witness uses two one-byte RET stubs
    already present in the linked image. It does not print. Its
    observations are the requested payload and main's status. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64SetupStoreBytes X64ELFMapping X64ELFMainCall
  X64ExecutionBound X64MainMoves X64CallerExecution X64PrintGuard X64OutputSteps
  X64OutputBytes X64OutputReturn X64PLTExecution X64PLTDispatch
  X64MainReturnFrame X64OutputService X64OutputServiceRet
  AguaLELFChecker AguaLELFWholeImage AguaLSourceOutput
  AguaLELFPrintRequest AguaLELFRequestImage AguaLELFCallerWord
  AguaLELFPrintBytes AguaLELFMainReturn.
Import X64Words X64 X64SetupStoreBytes X64ELFMapping X64ELFMainCall
  X64ExecutionBound X64MainMoves X64CallerExecution X64PrintGuard X64OutputSteps
  X64OutputBytes X64OutputReturn X64PLTExecution X64PLTDispatch
  X64MainReturnFrame X64OutputService X64OutputServiceRet
  AguaLELFChecker AguaLELFWholeImage AguaLSourceOutput
  AguaLELFPrintRequest AguaLELFRequestImage AguaLELFCallerWord
  AguaLELFPrintBytes AguaLELFMainReturn.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFReturnTrace.

Theorem sequential_body f value input mode rs d target body :
  Z.of_nat (List.length input) <= 64110976827376 -> jobs mode < 2 ->
  BodySpec (entry f value input mode rs d target) value body ->
  Completed f value input mode rs d target (withRet body).
Proof.
  intros Space Few Body. apply sequential_return; [exact Space|exact Few|].
  exact (service_from_body _ _ _ Body).
Qed.

(** Only these two slots are redirected. The other GOT entries
    retain their supplied values. *)
Definition stubs (other : Z -> word) (slot : Z) :=
  if slot =? 2642560 then site 4194304 1499878
  else if slot =? 2642472 then site 4194304 1500033
  else other slot.

Lemma stubs_distinct other : stubs other 2642560 <> stubs other 2642472.
Proof.
  change (site 4194304 1499878 <> site 4194304 1500033).
  intro Same. apply (f_equal U) in Same. unfold site in Same.
  rewrite !U_W in Same. discriminate.
Qed.

Lemma default_jobs : jobs (W 0) < 2.
Proof. change (0 < 2). lia. Qed.

Local Opaque W U site pltExecute stackPointer filePins linked.
Lemma stub_opcode other branch out :
  Loaded (dmem (machine out)) 4194304 ->
  BytesAt (dmem (machine out)) (pc (dispatched (stubs other) branch out)) returnAccept.
Proof.
  intro Code. unfold dispatched,slot. cbn [pc]. destruct (usesPuts branch).
  - exact (at_returnAccept _ _ Code).
  - exact (at_returnError _ _ Code).
Qed.

(** Recover gives the surviving code from the proof about the caller
    frame. Use a candidate popped state with precisely the current
    memory, then verify that the decoder takes that step. *)
Lemma stub_step other branch out target :
  let called := dispatched (stubs other) branch out in
  HasReturn called ->
  (forall resumed, Restores 4194304 called resumed ->
    LibraryReturn 4194304 called resumed target) ->
  exists resumed,
    OneRet called resumed /\
    LibraryReturn 4194304 called resumed target /\
    dmem (machine resumed) = dmem (machine called).
Proof.
  intros called [ret Saved] Recover.
  set (resumed := State (retData (machine called)) ret).
  assert (Frame : Restores 4194304 called resumed).
  { split; [exact Saved|]. split; [reflexivity|]. split; intros; reflexivity. }
  pose proof (Recover resumed Frame) as Ready.
  exists resumed. split; [|exact (conj Ready eq_refl)].
  exact (execute_ret (machine out) (pc called) ret
    (stub_opcode other branch out (proj1 (proj2 (proj2 Ready)))) Saved).
Qed.

Definition Continuous f other input mode rs d target :=
  let value := stubs other in
  let first := entry f value input mode rs d target in
  let initial := atChecker f value input mode rs d target in
  exists bound, forall bits, exists steps final rest branch n out last l resumed m result tail,
    let count := (9+(Datatypes.S steps+10+5+n)+1)%nat in
    let called := dispatched value (machine branch) out in
    (count + 1 + m <= bound)%nat /\ (m <= 4)%nat /\
    (n <= 25)%nat /\
    drive pltExecute 10 first bits = Some (State initial (startPC 4194304),bits) /\
    drive pltExecute (9+Datatypes.S steps) first bits = Some (final,rest) /\
    drive pltExecute (9+(Datatypes.S steps+10+5)) first bits =
      Some (branch,X64PrintGuard.skip (X64PrintGuard.skip rest)) /\
    drive pltExecute (9+(Datatypes.S steps+10+5+n)) first bits = Some (out,last) /\
    drive pltExecute count first bits = Some (called,last) /\
    drive pltExecute 1 called last = Some (resumed,last) /\
    drive pltExecute m resumed last = Some (State result target,tail) /\
    drive pltExecute (count+1+m) first bits = Some (State result target,tail) /\
    SourceResult input (filePins f) initial final branch out l /\
    Requested (linked (octet f)) value branch out l /\
    Invocation value called (lineBytes l) /\
    (regs (machine final) RDX <> W 1 ->
      l = sourceLine input (filePins f)) /\
    dmem result = dmem (machine called) /\
    regs result RSP = add (add (regs (machine branch) RSP) (W 8)) (W 8) /\
    regs result RAX = W (statusOf l) /\
    ReturnedCode input (filePins f) final result.

Theorem sequential_stubs f other input mode rs d target :
  Z.of_nat (List.length input) <= 64110976827376 -> jobs mode < 2 ->
  Continuous f other input mode rs d target.
Proof.
  intros Space Few.
  pose proof (sequential_file f (stubs other) input mode rs (place stackPointer target d)
    Space Few) as Run.
  unfold AguaLELFPrintRequest.Run in Run. cbv beta zeta in Run.
  destruct Run as [bound All]. unfold Continuous. cbv beta zeta.
  exists (bound+56)%nat. intro bits.
  destruct (All bits) as (steps & final & rest & branch & n & out & last & l &
    Limit & Cost & Enter & Check & Reach & Send & Jump &
    Source & Asked & Live & Recover & Finish).
  destruct (delivered _ _ _ _ _ _ _ _ _ (proj1 (linked_image (octet f))) Source Asked)
    as [Saved Invoke].
  pose proof (start_word f (stubs other) input mode rs d target Space) as Word.
  destruct (stub_step other (machine branch) out target Saved
    (fun resumed => Recover resumed target Word))
    as (resumed & Ret & Return & Kept).
  destruct (Finish resumed target last Return)
    as (m & result & tail & Bound & Tail & Exit & Stack & Preserved).
  rewrite (linked_pins f) in Source.
  exists steps,final,rest,branch,n,out,last,l,resumed,m,result,tail.
  split; [lia|]. split; [exact Bound|]. split; [exact Cost|].
  split; [exact Enter|]. split; [exact Check|].
  split; [exact Reach|]. split; [exact Send|]. split; [exact Jump|].
  split; [exact (Ret last)|]. split; [exact Tail|].
  split.
  - exact (drive_more _ _ _ _ _ _ _ _ _
      (drive_more _ _ _ _ _ _ _ _ _ Jump (Ret last)) Tail).
  - split; [exact Source|]. split; [exact Asked|]. split; [exact Invoke|].
    split; [exact Live|]. split; [exact (eq_trans Preserved Kept)|].
    split; [exact Stack|]. split; [exact Exit|].
    exact (status_source _ _ _ _ _ _ _ _ Source Exit).
Qed.

Corollary default_stubs f other input rs d target :
  Z.of_nat (List.length input) <= 64110976827376 ->
  Continuous f other input (W 0) rs d target.
Proof. intro Space. exact (sequential_stubs f other input (W 0) rs d target Space default_jobs). Qed.

End AguaLELFReturnTrace.
Print Assumptions AguaLELFReturnTrace.sequential_body
  AguaLELFReturnTrace.stubs_distinct AguaLELFReturnTrace.default_stubs.
