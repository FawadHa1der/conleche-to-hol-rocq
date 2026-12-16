(** Classify the actual un-inlined phase result without consulting any
    machine state. The driver can take a resource exit before that result
    is available. Every live return must use this source classification. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64PrintGuard X64OutputExecution
  X64OutputSteps X64OutputReason X64OutputPaths X64OutputTable X64OutputTagged
  X64OutputBoundary AguaL AguaLStatementContract AguaLDriverSuccess
  AguaLDriverPhases AguaLDriverPhaseHeap AguaLDriverErrorObservation
  AguaLProcessStatus AguaLPendingDriver AguaCheckerDriverAcceptance
  AguaLReasonWord AguaLELFOutput.
Import ListNotations X64Words X64 X64PrintGuard X64OutputExecution
  X64OutputSteps X64OutputReason X64OutputPaths X64OutputTable X64OutputTagged
  X64OutputBoundary AguaLStatementContract AguaLDriverSuccess
  AguaLDriverPhases AguaLDriverPhaseHeap AguaLDriverErrorObservation
  AguaLProcessStatus AguaLPendingDriver AguaLReasonWord AguaLELFOutput.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLSourceOutput.

Inductive line :=
| Exhausted
| Accept
| Plain (v : word)
| Failure (e : AguaL.error).

Definition classifyResult (r : AguaL.result (list word * AguaL.mem)) :=
  match r with
  | AguaL.Ok (vs,_) =>
      let v := hd (W 0) vs in
      if X64Words.eqb v checkerAccept then Accept else Plain v
  | AguaL.Error AguaL.OutOfFuel => Exhausted
  | AguaL.Error e => Failure e
  end.

Definition sourceLine input pins := classifyResult (phases input pins).

Definition statusOf l : Z :=
  match l with
  | Accept => 0
  | Exhausted | Plain _ => 3
  | Failure e =>
      let c := tag (errorCode e) in
      if c =? 2 then 2 else if c =? 1 then 1 else 3
  end.

(** Link the call target, format pointer, saved return address and
    variadic arguments. For every error the message pointer must be
    obtained by the bounded load, even when the reason is zero. *)
Definition CallFor b d out l :=
  match l with
  | Exhausted => OutputAt b 2633632 1499891 11070 d out
  | Accept => OutputAt b 2633632 1499875 10639 d out
  | Plain v => OutputAt b 2633456 1499858 4713 d out /\
      regs (machine out) RSI = v /\ regs (machine out) RAX = W 0
  | Failure e =>
      let x := errorCode e in
      OutputAt b 2633456 (resumeAt (tag x)) (formatOf (tag x)) d out /\
      regs (machine out) RAX = W 0 /\
      regs (machine out) RSI = site b (if why x =? 0 then 4286 else 11080) /\
      exists raw, load 4 (dmem d) (tableEntry b (why x)) = Some raw /\
        regs (machine out) RDX = site b (1454308 + sign32 raw)
  end.

Local Lemma accept_word : acceptWord = checkerAccept.
Proof. reflexivity. Qed.
Local Lemma two_not_one : W 2 <> W 1.
Proof. intro Same. apply (f_equal U) in Same. rewrite !U_W in Same. discriminate Same. Qed.
Local Opaque W U phases phaseA checkerAccept acceptWord checker_error_tag.

Theorem source_accept_iff input pins :
  sourceLine input pins = Accept <-> CompletedPending input pins.
Proof.
  split.
  - unfold sourceLine. destruct (phases input pins) as [[vs m]|e] eqn:Run.
    + cbn [classifyResult].
      destruct (X64Words.eqb (hd (W 0) vs) checkerAccept) eqn:Head;
        intro Eq; [|discriminate Eq].
      apply (proj1 (source_accept input pins)).
      apply (proj2 (checker_phases_accept input pins)).
      exists vs,m. exact (conj Run (proj1 (X64Words.eqb_spec _ _) Head)).
    + destruct e; intro Eq; discriminate Eq.
  - intros (m & count & last & Hand & Pending).
    assert (Run : phases input pins = AguaL.Ok ([checkerAccept],last)).
    { apply (proj2 (completed input pins [checkerAccept] last)).
      right. exists m,count. exact (conj Hand (conj Pending eq_refl)). }
    unfold sourceLine. rewrite Run. cbn [classifyResult hd]. now rewrite X64Words.eqb_refl.
Qed.

Lemma nonfuel_error e : e <> AguaL.OutOfFuel ->
  classifyResult (AguaL.Error e) = Failure e.
Proof. destruct e; intro Different; [contradiction|reflexivity|reflexivity|reflexivity]. Qed.

Lemma failure_call b d out e :
  regs d RDI = errorCode e -> TaggedOutput b d out ->
  ReasonIndex (errorCode e) -> CallFor b d out (Failure e).
Proof.
  intros Arg Sent [Bound _].
  unfold TaggedOutput in Sent. cbv zeta in Sent. rewrite Arg in Sent.
  destruct Sent as [Place [Zero [Sep [Bad|[_ Entry]]]]].
  - exact (False_rect _ ((Z.lt_irrefl 639)
      (Z.lt_le_trans _ _ _ (proj1 Bad) (proj2 Bound)))).
  - exact (conj Place (conj Zero (conj Sep Entry))).
Qed.

Definition SourceEvidence input pins l :=
  match l with
  | Exhausted => True
  | Accept => CompletedPending input pins
  | Plain v => v = W 1 /\ exists m, phaseA input pins = AguaL.Ok ([W 1],m)
  | Failure e =>
      phases input pins = AguaL.Error e /\ e <> AguaL.OutOfFuel /\
      ReasonIndex (errorCode e) /\ (tag (errorCode e) <> 0 -> Trace input pins e)
  end.

Definition Corresponds input pins b final branch out l :=
  ((regs final RDX = W 1 /\ l = Exhausted) \/
   (regs final RDX <> W 1 /\ l = sourceLine input pins /\ l <> Exhausted)) /\
  SourceEvidence input pins l /\ exitCode final = statusOf l /\
  CallFor b branch out l.

Theorem classify_call base ip pp input pins b final branch out :
  Reply base ip pp input pins final ->
  regs branch RDI = regs final RAX -> regs branch RSI = regs final RDX ->
  Output b branch out ->
  exists l, Corresponds input pins b final branch out l.
Proof.
  intros ReplyOK Arg Status Sent. unfold Output, accepted in Sent.
  rewrite Status, Arg, accept_word in Sent.
  destruct ReplyOK as [Resource|[[Ok (vs & m & Run & Word & _)]|
    [Error (e & Run & Live & Word)]]].
  - exists Exhausted. split; [left; exact (conj Resource eq_refl)|].
    split; [exact I|]. split; [exact (exit_resource _ Resource)|].
    rewrite Resource, X64Words.eqb_refl,
      (proj2 (X64Words.eqb_false _ _) (not_eq_sym (proj1 driver_status_distinct))) in Sent.
    exact Sent.
  - assert (Live : regs final RDX <> W 1)
      by (rewrite Ok; exact (proj1 driver_status_distinct)).
    rewrite Ok, Word, X64Words.eqb_refl,
      (proj2 (X64Words.eqb_false _ _) (proj1 driver_status_distinct)) in Sent.
    destruct (proj1 (completed input pins vs m) Run) as [[First Values]|
      (h & n & Hand & Pending & Values)]; subst vs.
    + exists (Plain (W 1)).
      pose proof (proj2 (X64Words.eqb_false _ _) reject_distinct) as Different.
      split.
      * right. split; [exact Live|]. split; [|intro Eq; discriminate Eq].
        unfold sourceLine. rewrite Run. cbn [classifyResult hd]. now rewrite Different.
      * split; [split; [reflexivity|exists m; exact First]|]. split.
        -- rewrite (exit_ok final Ok), Word. cbn [hd]. now rewrite Different.
        -- cbn [hd andb] in Sent. rewrite Different in Sent.
           destruct Sent as [Place [Value Zero]]. split; [exact Place|].
           split; [exact Value|exact Zero].
    + exists Accept.
      assert (Done : CompletedPending input pins).
      { exists h,n,m. exact (conj Hand Pending). }
      split.
      * right. split; [exact Live|]. split; [|intro Eq; discriminate Eq].
        exact (eq_sym (proj2 (source_accept_iff input pins) Done)).
      * split; [exact Done|]. split.
        -- rewrite (exit_ok final Ok), Word. cbn [hd]. now rewrite X64Words.eqb_refl.
        -- cbn [hd andb] in Sent. rewrite X64Words.eqb_refl in Sent. exact Sent.
  - exists (Failure e). split.
    + right. split; [rewrite Error; exact two_not_one|]. split; [|intro Eq; discriminate Eq].
      unfold sourceLine. rewrite Run. exact (eq_sym (nonfuel_error e Live)).
    + pose proof (AguaLReasonWord.failure input pins e Run) as Witness.
      split; [exact (conj Run (conj Live Witness))|]. split.
      * rewrite (exit_abort final Error), Word. exact (class_status (errorCode e)).
      * rewrite Error,
          (proj2 (X64Words.eqb_false _ _) (not_eq_sym (proj2 driver_status_distinct))),
          (proj2 (X64Words.eqb_false _ _) two_not_one) in Sent.
        exact (failure_call b branch out e (eq_trans Arg Word) Sent (proj1 Witness)).
Qed.

Local Lemma distinct_format off :
  0 <= off <= 11070 -> off <> 10639 ->
  site 4194304 off <> site 4194304 10639.
Proof.
  intros Range Different Equal. apply (f_equal U) in Equal. unfold site in Equal.
  rewrite !U_W, !Z.mod_small in Equal by (unfold wordModulus; lia). lia.
Qed.

(** The concrete format pointer distinguishes an accept request from
    every other output call before any library effect takes place. *)
Theorem accept_pointer d out l : CallFor 4194304 d out l ->
  (regs (machine out) RDI = site 4194304 10639 <-> l = Accept).
Proof.
  destruct l as [| |v|e].
  - intros [_ [Ptr _]]. rewrite Ptr. split.
    + intro Same. exact (False_rect _ (distinct_format 11070 ltac:(lia) ltac:(lia) Same)).
    + intro Eq. discriminate Eq.
  - intros [_ [Ptr _]]. split; [intro; reflexivity|intro; exact Ptr].
  - intros [[_ [Ptr _]] _]. rewrite Ptr. split.
    + intro Same. exact (False_rect _ (distinct_format 4713 ltac:(lia) ltac:(lia) Same)).
    + intro Eq. discriminate Eq.
  - intros [[_ [Ptr _]] _]. rewrite Ptr. split.
    + intro Same. exfalso. revert Same.
      unfold formatOf. destruct (tag (errorCode e) =? 2), (tag (errorCode e) =? 1);
        apply distinct_format; lia.
    + intro Eq. discriminate Eq.
Qed.

Lemma live_result input pins b final branch out l :
  Corresponds input pins b final branch out l ->
  regs final RDX <> W 1 -> l = sourceLine input pins.
Proof.
  intros [[[Exit _]|[_ [Same _]]] _] Live.
  - exact (False_rect _ (Live Exit)).
  - exact Same.
Qed.

Theorem fuel_exhaustion input pins b final branch out l :
  Corresponds input pins b final branch out l ->
  phases input pins = AguaL.Error AguaL.OutOfFuel ->
  regs final RDX = W 1 /\ l = Exhausted.
Proof.
  intros [[Resource|[_ [Same Different]]] _] Fuel; [exact Resource|].
  unfold sourceLine in Same. rewrite Fuel in Same.
  exact (False_rect _ (Different Same)).
Qed.

End AguaLSourceOutput.
Print Assumptions
  AguaLSourceOutput.source_accept_iff
  AguaLSourceOutput.classify_call
  AguaLSourceOutput.accept_pointer
  AguaLSourceOutput.fuel_exhaustion.
