(** The first failing check_value_group uses the PEND and EREC arrays
    returned by phase A, even after scratch_enter and all preceding
    successful checks. No final heap is observable on the abort path. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 AguaL AguaLFrontIdGet AguaLEnvRec
  AguaCheckerSourceProgram AguaLPendingPhaseB AguaLPendingDriver AguaLPendingItem
  AguaLPendingRange AguaLPendingReads AguaLPendingPool AguaLPendingDecode
  AguaLPendingDecodedCalls AguaLPendingAbortItem AguaLPendingFailure
  AguaLDriverErrorObservation AguaLDriverPhases AguaLProcessStatus.
Import ListNotations X64Words X64 AguaL AguaLEnvRec AguaLPendingPhaseB AguaLPendingDriver
  AguaLPendingItem AguaLPendingRange AguaLPendingReads AguaLPendingDecode
  AguaLPendingDecodedCalls AguaLPendingAbortItem AguaLPendingFailure
  AguaLDriverErrorObservation AguaLDriverPhases AguaLProcessStatus.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingFailedReads.

Local Opaque AguaCheckerSourceProgram invoke exec U W add mul decVG phaseA.
Definition FailedRead m i code :=
  exists g v k s,
    nth_error (records m) (3*i) = Some g /\
    nth_error (records m) (3*i+2) = Some v /\
    records (heap s) = records m /\ erecP (heap s) = erecP m /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "check_value_group" [v;g] s = Error (Aborted code).

Lemma failing_read m i tag fuel code :
  FailedGroup fuel (W (Z.of_nat i)) tag m code ->
  Z.of_nat i < 4611686018427387904 -> FailedRead m i code.
Proof.
  intros (k & evs & entered & g & v & _ & Enter & First & Third & Check) Small.
  pose proof (preserves "scratch_enter" _ _ _ _ _ eq_refl Enter) as Frame.
  pose proof (AguaLPendingPool.pool _ _ _ _ _ _ AguaLPendingPool.enter Enter) as Pool.
  change (records (heap entered) = records m) in Frame.
  assert (Index : U (W (Z.of_nat i)) = Z.of_nat i).
  { rewrite U_W. apply Z.mod_small. unfold wordModulus. lia. }
  assert (Guard : U (W (Z.of_nat i)) < 4611686018427387904) by (rewrite Index; exact Small).
  destruct (addresses _ Guard) as [Base Upper].
  pose proof (observed (heap entered) (mul (W 3) (W (Z.of_nat i))) g (3*i)%nat ltac:(rewrite Base, Index; lia) First) as Handle.
  pose proof (observed (heap entered) (add (mul (W 3) (W (Z.of_nat i))) (W 2)) v (3*i+2)%nat ltac:(rewrite Upper, Index; lia) Third) as Visible.
  rewrite Frame in Handle, Visible.
  exists g,v,k,(setLoc (setLoc (setLocs entered [4%nat] evs) 2 g) 3 v).
  exact (conj Handle (conj Visible (conj Frame (conj Pool Check)))).
Qed.

Definition DecodedFailure m j pc code :=
  exists g i v k s,
    nth_error (records m) (3*j) = Some g /\
    nth_error (records m) (3*j+1) = Some i /\
    nth_error (records m) (3*j+2) = Some v /\
    Z.to_nat (U i) = pos pc /\ Z.to_nat (U v) = vis pc /\
    records (heap s) = records m /\ erecP (heap s) = erecP m /\
    decVG (erecP (heap s)) (Z.to_nat (U g)) = Some (vg pc) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "check_value_group" [v;g] s = Error (Aborted code).

Lemma decoded_failure m j pc code :
  decPend m j = Some pc -> FailedRead m j code -> DecodedFailure m j pc code.
Proof.
  intros Decode (g & v & k & s & Handle & Visible & Frame & Pool & Call).
  destruct (proj1 (decPend_spec _ _ _) Decode) as (g' & i & v' & G & I & V & VG & Pos & Vis).
  unfold records in Handle, Visible. rewrite Handle in G. rewrite Visible in V.
  injection G as SameG. injection V as SameV. subst g' v'.
  exists g,i,v,k,s. split; [exact Handle|]. split; [exact I|]. split; [exact Visible|].
  split; [exact Pos|]. split; [exact Vis|]. split; [exact Frame|]. split; [exact Pool|].
  split; [rewrite Pool; exact VG|exact Call].
Qed.

Definition FailureTrace input pins code :=
  exists m n i, Handoff input pins m n /\ Z.of_nat i < U n /\
    (forall j, (j < i)%nat -> ReadAt m j) /\ FailedRead m i code /\
    forall queue, PendR m queue ->
      (i < List.length queue)%nat /\
      (forall j, (j < i)%nat -> DecodedCall m j (nth j queue defaultPending)) /\
      DecodedFailure m i (nth i queue defaultPending) code.

Theorem failed_reads input pins code :
  FailingItem input pins code -> FailureTrace input pins code.
Proof.
  intros (m & n & fuel & tag & i & k & start & Hand & _ & _ & _ &
          Inside & Small & _ & Order & _ & Group).
  destruct (all_reads _ _ _ _ _ Order) as [Frame [Pool Reads]].
  rewrite entry_records in Frame. rewrite AguaLPendingPool.entry_pool in Pool.
  assert (Earlier : forall j, (j < i)%nat -> ReadAt m j).
  { intros j Before. specialize (Reads j ltac:(lia)).
    unfold ReadAt in Reads |- *. rewrite entry_records, AguaLPendingPool.entry_pool in Reads.
    exact Reads. }
  pose proof (failing_read _ _ _ _ _ Group Small) as Failed.
  unfold FailedRead in Failed. rewrite Frame, Pool in Failed.
  exists m,n,i. split; [exact Hand|]. split; [exact Inside|].
  split; [exact Earlier|]. split; [exact Failed|].
  intros queue [Count Recs _]. destruct Hand as [_ [_ [Load _]]].
  unfold pendCount in Count. rewrite (AguaLFrontIdGet.front_id_ld64 _ _ _ _ Load) in Count.
  assert (Live : (i < List.length queue)%nat) by lia.
  split; [exact Live|]. split.
  - intros j Before. exact (observed_call _ _ _ (Recs j ltac:(lia)) (Earlier j Before)).
  - exact (decoded_failure _ _ _ _ (Recs i Live) Failed).
Qed.

Theorem process_origin input pins d t :
  PhaseObservation input pins d -> Exact input pins d ->
  (t = 1 \/ t = 2) -> exitCode d = t ->
  regs d RDX = W 2 /\ checker_error_tag (regs d RAX) = W t /\
  (phaseA input pins = Error (Aborted (regs d RAX)) \/
   FailureTrace input pins (regs d RAX)).
Proof.
  intros Phase [_ [Reject [Decline _]]] Class Exit.
  assert (Witness : Cause input pins d t).
  { destruct Class as [One|Two]; subst t; [apply (proj1 Reject)|apply (proj1 Decline)]; exact Exit. }
  destruct Witness as [Live (code & Tag & Source)].
  destruct (recover _ _ _ _ Phase Live Source) as [Status Word].
  split; [exact Status|]. rewrite Word. split; [exact Tag|].
  destruct Source as [First|Failure]; [left; exact First|right; exact (failed_reads _ _ _ Failure)].
Qed.

End AguaLPendingFailedReads.
Print Assumptions AguaLPendingFailedReads.failed_reads.
Print Assumptions AguaLPendingFailedReads.process_origin.
