(** Move the external boundary to the instruction just before the
    library returns. A frame condition there suffices to recover the
    caller's PC and the popped stack pointer by decoding the RET. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64ExecutionBound X64SetupStoreBytes X64CallerExecution X64PLTExecution
  X64OutputSteps X64OutputBytes X64OutputReturn X64MainReturnFrame
  X64OutputService.
Import X64Words X64 X64Memory X64MemoryFrames X64ExecutionBound
  X64SetupStoreBytes X64CallerExecution X64PLTExecution X64OutputSteps
  X64OutputBytes X64OutputReturn X64MainReturnFrame X64OutputService.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64OutputServiceRet.

(** Keep 24 bytes starting at the library's incoming RSP. These are
    the three words consumed by RET, POP and RET. The PC of the
    foreign instruction may be any address holding the opcode C3. *)
Definition BeforeRet called stop :=
  let old := machine called in let now := machine stop in
  BytesAt (dmem now) (pc stop) returnAccept /\
  regs now RSP = regs old RSP /\
  (forall i, (i < 24)%nat ->
    dmem now (offset (regs old RSP) i) = dmem old (offset (regs old RSP) i)) /\
  (forall i, (i < 207)%nat ->
    dmem now (offset (site 4194304 1499827) i) =
    dmem old (offset (site 4194304 1499827) i)).

Definition OneRet stop resumed :=
  forall bits, drive pltExecute 1 stop bits = Some (resumed,bits).

Local Opaque W U pltExecute.
Lemma execute_ret d p target :
  BytesAt (dmem d) p returnAccept ->
  load 8 (dmem d) (regs d RSP) = Some (U target) ->
  OneRet (State d p) (State (retData d) target).
Proof.
  intros Code Read bits.
  assert (Site : site (U p) 0 = p).
  { unfold site. rewrite Z.add_0_l. apply W_U. }
  rewrite <- Site in Code.
  pose proof (ret_caller (U p) 0 d target bits Read Code) as Ret.
  rewrite Site in Ret. cbn [drive]. rewrite (lift_caller_step _ _ _
    (lift_output_step _ _ _ Ret)). reflexivity.
Qed.

Lemma pop_frame called stop :
  HasReturn called -> BeforeRet called stop ->
  exists resumed, OneRet stop resumed /\ Restores 4194304 called resumed.
Proof.
  destruct stop as [d p]. intros [target Saved].
  unfold BeforeRet. cbn [machine pc]. intros (Code & SP & Keep & Text).
  assert (Read : load 8 (dmem d) (regs d RSP) = Some (U target)).
  { rewrite SP, <- Saved. apply load_ext. intros i I. apply Keep. lia. }
  exists (State (retData d) target). split; [exact (execute_ret d p target Code Read)|].
  unfold Restores. cbn [machine pc retData setReg dmem regs].
  rewrite putReg_same, SP. split; [exact Saved|]. split; [reflexivity|].
  split; [|exact Text]. intros i I.
  assert (Plus : add (regs (machine called) RSP) (W 8) =
      offset (regs (machine called) RSP) 8).
  { unfold add,offset. rewrite U_W. reflexivity. }
  rewrite Plus, offset_add. apply Keep. lia.
Qed.

(** The foreign body may perform arbitrary work through its last
    instruction boundary. It supplies the output and the pre-RET
    frame only. It does not choose the return PC or advance RSP. *)
Definition BodySpec entry value (body : Service) :=
  forall n bits s left xs,
    drive pltExecute n entry bits = Some (s,left) ->
    HasReturn s -> Invocation value s xs ->
    (exists bytes stop, body s bytes stop) /\
    (forall bytes stop, body s bytes stop ->
      bytes = xs /\ BeforeRet s stop).

Definition withRet (body : Service) s bytes resumed :=
  exists stop, body s bytes stop /\ OneRet stop resumed.

Theorem service_from_body entry value body :
  BodySpec entry value body -> Serves entry value (withRet body).
Proof.
  intros Spec n bits s left xs Run Saved Call.
  destruct (Spec n bits s left xs Run Saved Call) as [Returns Every].
  split.
  - destruct Returns as (bytes & stop & Body).
    destruct (pop_frame _ _ Saved (proj2 (Every _ _ Body))) as (resumed & Ret & _).
    exists bytes,resumed,stop. exact (conj Body Ret).
  - intros bytes resumed (stop & Body & Ret).
    destruct (Every bytes stop Body) as [Output Frame].
    destruct (pop_frame s stop Saved Frame) as (other & Step & Restored).
    specialize (Ret bits). rewrite (Step bits) in Ret.
    injection Ret as Same. subst other. exact (conj Output Restored).
Qed.

End X64OutputServiceRet.
Print Assumptions X64OutputServiceRet.service_from_body.
