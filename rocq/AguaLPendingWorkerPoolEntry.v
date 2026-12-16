(** All reached statements inherit the low-tier row bounds and the empty
    high string tier, even inside the bodies of pool primitives. A
    successful scratch_enter establishes the required starting state. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceFacts AguaLBcePostContract AguaLBcePost
  AguaLProtectedControlCell AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaStoreReadFrame AguaLPendingLqPath AguaLPendingScratchPool
  AguaCheckerSourceProgram AguaLBce AguaLPendingPersistentCode AguaLPendingPersistentFrame
  AguaLPendingWorkerNames AguaLPendingPoolHistory AguaLPendingGraphBoundary
  AguaLPendingWorkerLeaves AguaLPendingPoolSites AguaLPendingPoolArithmetic.
Import ListNotations X64Words AguaL AguaLStage AguaLBceFacts AguaLBcePostContract AguaLBcePost
  AguaLProtectedControlCell AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaStoreReadFrame AguaLPendingLqPath AguaLPendingScratchPool.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerPoolEntry.
Local Notation P := AguaCheckerSourceProgram.

Module C := AguaLPendingPersistentCode.
Module F := AguaLPendingPersistentFrame.
Module N := AguaLPendingWorkerNames.
Module H := AguaLPendingPoolHistory.
Module B := AguaLPendingGraphBoundary.
Module L := AguaLPendingWorkerLeaves.
Module Sites := AguaLPendingPoolSites.
Module Math := AguaLPendingPoolArithmetic.

Definition node f :=
  C.active f = true /\ C.push f = false /\ L.ordinary Sites.rules f = true.
Lemma roots : node "infer" /\ node "whnf".
Proof. vm_compute. repeat split; reflexivity. Qed.

Definition EmptyStrings m := count (constructorSchema CStr) m (W 1) = W 0.
Definition Entry m := C.opened m /\ Ready m /\ EmptyStrings m /\ High m.
Definition index := add (countAddress (constructorSchema CStr)) (W 1).
Definition control := controlSafeb index C.active.

Local Opaque AguaCheckerSourceProgram exec invoke W U.
Lemma closed : ControlClosed index C.active P.
Proof.
  intros f fd Active Lookup.
  pose proof (N.closed _ N.checked _ _ Active Lookup CStr (or_intror (or_introl eq_refl))) as Safe.
  unfold N.safe in Safe. apply andb_true_iff in Safe as [_ Good]. exact Good.
Qed.
Theorem enter k s vs t :
  Ready (heap s) -> invoke P (exec P k) "scratch_enter" [] s = Ok (vs,t) ->
  Entry (heap t).
Proof.
  intros Before Run. destruct (B.entry _ _ _ _ Run) as [Room Frame].
  split; [exact (proj1 (B.enter _ _ _ _ Run))|].
  split; [exact (H.enter _ _ _ _ Run Before)|].
  split; [|exact (AguaLPendingScratchPool.high _ _ _ _ Run)].
  unfold EmptyStrings.
  rewrite (read_frame_count _ _ _ (B.stores _ _ Frame CStr) (W 1) eq_refl).
  exact (B.reset_empty _ _ _ Room).
Qed.

Lemma worker k f args s vs t : node f -> Entry (heap s) ->
  invoke P (exec P k) f args s = Ok (vs,t) -> Entry (heap t).
Proof.
  intros [Active [Free Allowed]] [Open [Before [Empty Hot]]] Run.
  pose proof (F.invoke_frame _ _ _ _ _ _ _ C.checked (F.exec_sound _ k C.checked)
    Active ltac:(intro Push; rewrite Free in Push; discriminate Push) Open Run) as Frame.
  pose proof (L.effect Sites.rules Keeps Sites.checked
    (fun m t S => same m t (proj1 S) (proj2 S)) chain (Sites.leaves Math.all_operations)
    k f args s vs t Allowed Run (proj1 Before) Hot) as [Small [Warm _]].
  split; [exact (F.flag _ _ Frame Open)|].
  split; [exact (H.carry _ _ (H.active _ _ Frame) Before Small)|].
  split; [|exact Warm].
  exact (eq_trans (call_control_preserved index C.active P k _ _ _ _ _ closed Active Run) Empty).
Qed.

Definition InitialRows fixed s := C.Locked fixed s /\ Ready (heap s) /\ EmptyStrings (heap s).
Definition Here owner c s := C.safe (C.push owner) c = true /\
  control c = true /\ InitialRows (C.push owner) s.

Lemma after k fixed c s mid :
  C.safe fixed c = true -> control c = true -> InitialRows fixed s ->
  step P (exec P k) c s = Ok (Normal,mid) -> InitialRows fixed mid.
Proof.
  intros Safe Guard [Lock [Before Empty]] Prefix.
  assert (Run : exec P (Datatypes.S k) c s = Ok (Normal,mid))
    by (rewrite exec_unroll; exact Prefix).
  destruct (F.exec_sound _ _ C.checked _ _ _ _ _ Safe Lock Run) as [Frame Lock'].
  split; [exact Lock'|]. split.
  - apply (H.carry _ _ (H.active _ _ Frame) Before).
    pose proof (post_sizes (@fsound_exec P (Datatypes.S k) c s AguaLBce.empty Normal mid
      Run (holds_empty _))) as Sizes.
    unfold Upper. rewrite (proj2 Sizes (Tiered 0 true)). exact (proj1 Before).
  - exact (eq_trans
      (exec_control_preserved index C.active P _ closed _ _ _ _ Guard Run) Empty).
Qed.

Theorem path root fuel actual initial owner n c s :
  node root -> Entry initial ->
  Reach root fuel actual initial owner n c s -> Here owner c s.
Proof.
  intros [Active [Free Ordinary]] [Open [Before [Empty Hot]]] Path.
  induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - split; [exact (C.closed _ C.checked _ _ Active Lookup)|].
    split; [exact (closed _ _ Active Lookup)|].
    split; [split; [exact Open|rewrite Free; discriminate]|exact (conj Before Empty)].
  - destruct IH as [Safe [Ctl Start]].
    cbn [C.safe] in Safe. apply andb_true_iff in Safe as [A _].
    unfold control in Ctl. cbn [controlSafeb] in Ctl. apply andb_true_iff in Ctl as [B _].
    exact (conj A (conj B Start)).
  - destruct IH as [Safe [Ctl Start]].
    cbn [C.safe] in Safe. apply andb_true_iff in Safe as [A More].
    apply orb_true_iff in More as [Ends|Next].
    + exfalso. exact (C.exits_no_normal _ _ _ _ _ (proj1 (proj1 Start)) Ends Prefix).
    + unfold control in Ctl. cbn [controlSafeb] in Ctl. apply andb_true_iff in Ctl as [D E].
      exact (conj Next (conj E (after _ _ _ _ _ A D Start Prefix))).
  - destruct IH as [Safe [Ctl Start]].
    cbn [C.safe] in Safe. apply andb_true_iff in Safe as [A X].
    unfold control in Ctl. cbn [controlSafeb] in Ctl. apply andb_true_iff in Ctl as [D E].
    destruct value; [exact (conj A (conj D Start))|exact (conj X (conj E Start))].
  - exact IH.
  - destruct IH as [Safe [Ctl Start]].
    exact (conj Safe (conj Ctl (after k _ a s mid Safe Ctl Start Body))).
  - destruct IH as [Safe [Ctl [Lock [R Zero]]]].
    cbn [C.safe] in Safe. apply andb_true_iff in Safe as [A D].
    apply andb_true_iff in A as [_ Allowed].
    split; [exact (C.closed _ C.checked _ _ Allowed Lookup)|].
    split; [exact (closed _ _ Allowed Lookup)|].
    split; [|exact (conj R Zero)].
    split; [exact (proj1 Lock)|]. intro Push.
    rewrite Push in D. pose proof (F.first_tier args _ _ D Args) as One.
    destruct values; exact One.
Qed.
End AguaLPendingWorkerPoolEntry.
