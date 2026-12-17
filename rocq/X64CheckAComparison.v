(** Compare the source observed at the actual return from check_a with
    a completed ABI call. The ABI can take a resource exit. An active
    driver either reports the same first-phase error or returns the
    unmarked word or runs phase B on exactly the heap of phase A. The
    check_a path can itself reach ca_exhausted, kept separately below. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64CheckerCallBytes
  X64FrontRejectSource X64DriverCheckAReturn X64DriverCheckAComplete X64CheckAFuel
  AguaL AguaLStatementContract AguaLDriverSource AguaLDriverObservation
  AguaLDriverErrorObservation AguaCheckerCompleteDriverExecution.
Import ListNotations X64Words X64 X64CheckerCallBytes X64FrontRejectSource
  X64DriverCheckAReturn X64DriverCheckAComplete X64CheckAFuel
  AguaLStatementContract AguaLDriverSource AguaLDriverObservation AguaLDriverErrorObservation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64CheckAComparison.
Local Opaque checkOriginal checkerDriverFirst checkerDriverSecond.

Definition ValueReply input pins v m d :=
  checkerDriverFirst input pins = AguaL.Ok ([v],m) /\
  ((U v < halfModulus /\
    checkerDriverResult input pins = AguaL.Ok ([v],m) /\
    regs d RDX = W 0 /\ regs d RAX = v) \/
   (halfModulus <= U v /\
    checkerDriverResult input pins = checkerDriverSecond (sub v (W halfModulus)) m /\
    SourceReply (checkerDriverSecond (sub v (W halfModulus)) m) d)).

Lemma value_reply input pins v m d :
  SourceReply (checkerDriverResult input pins) d -> regs d RDX <> W 1 ->
  checkerDriverFirst input pins = AguaL.Ok ([v],m) -> ValueReply input pins v m d.
Proof.
  intros Reply Active First. split; [exact First|].
  assert (Select : checkerDriverResult input pins =
    if U v <? halfModulus then AguaL.Ok ([v],m) else checkerDriverSecond (sub v (W halfModulus)) m).
  { unfold checkerDriverResult. rewrite First. reflexivity. }
  revert Select. destruct (U v <? halfModulus) eqn:Choice; intro Select.
  - left. split; [exact (proj1 (Z.ltb_lt _ _) Choice)|]. split; [exact Select|].
    apply (proj2 (reply_accepts _ _ v Reply)). split; [exact Active|].
    exists [v],m. exact (conj Select eq_refl).
  - right. split; [exact (proj1 (Z.ltb_ge _ _) Choice)|]. split; [exact Select|].
    rewrite <- Select. exact Reply.
Qed.

Lemma error_reply input pins e d :
  SourceReply (checkerDriverResult input pins) d -> regs d RDX <> W 1 ->
  e <> AguaL.OutOfFuel -> checkerDriverFirst input pins = AguaL.Error e ->
  regs d RDX = W 2 /\ regs d RAX = errorCode e.
Proof.
  intros Reply Active NotFuel First.
  apply (proj2 (source_reply_error _ _ (errorCode e) Reply)). split; [exact Active|].
  exists e. split.
  - exact (proj1 (source_error_result input pins e) (or_introl First)).
  - exact (conj NotFuel eq_refl).
Qed.

Definition Agreement b input pins u d :=
  regs d RDX = W 1 \/
  (regs d RDX <> W 1 /\
   checkerDriverFirst input pins <> AguaL.Error AguaL.OutOfFuel /\
   checkerDriverFirst input pins = checkOriginal input pins /\
   (pc u = exhaustedPC b \/
    (pc u = afterCall b /\ exists m, ValueReply input pins (regs (machine u) RAX) m d) \/
    exists e, e <> AguaL.OutOfFuel /\
      ((pc u = W (b + 1763547) /\ PlainError e) \/
       (pc u = W (b + 1763554) /\ e = AguaL.Aborted (regs (machine u) RBX))) /\
      checkerDriverFirst input pins = AguaL.Error e /\
      regs d RDX = W 2 /\ regs d RAX = errorCode e)).

Theorem compare_reply b G input pins u d :
  SourceReply (checkerDriverResult input pins) d ->
  (Stopped b input pins u \/ exists m, Normal b G input pins m u) ->
  Agreement b input pins u d.
Proof.
  intros Reply Cases. destruct (eqb (regs d RDX) (W 1)) eqn:Status.
  - left. exact (proj1 (eqb_spec _ _) Status).
  - pose proof (proj1 (eqb_false _ _) Status) as Active.
    destruct (active_first input pins d Reply Active) as [NotFuel Same].
    right. split; [exact Active|]. split; [exact NotFuel|]. split; [exact Same|].
    destruct Cases as [[Resource|(e & Live & PC & _ & Error)]|[m OK]].
    + left. exact Resource.
    + right. right. exists e. split; [exact Live|]. split; [exact PC|].
      pose proof (eq_trans Same Error) as First. split; [exact First|].
      exact (error_reply input pins e d Reply Active Live First).
    + right. left. split; [exact (nr_pc _ _ _ _ _ _ OK)|]. exists m.
      exact (value_reply input pins (regs (machine u) RAX) m d Reply Active
        (eq_trans Same (proj2 (nr_source _ _ _ _ _ _ OK)))).
Qed.
End X64CheckAComparison.
