(** A promoted string copies its payload before clearing the mode.
    The only residual concerns live slices in the actual input of a
    successful taken copy. The skipped case uses no pool hypotheses. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage
  AguaLArenaPool AguaLArenaNameStringPromotionBracket AguaLPendingGraphPromote
  AguaLPendingPromoteNames AguaLPendingPromoteBracket
  AguaLPendingPromoteCopy AguaLPendingPromoteSlices
  AguaCheckerSourcePart040 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage
  AguaLArenaPool AguaLArenaNameStringPromotionBracket AguaLPendingGraphPromote
  AguaLPendingPromoteNames.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLPendingPromoteString.
Local Notation P := AguaCheckerSourceProgram.
Lemma string_code : lookup P "pi_nstr" = Some AguaCheckerSourceFn1282.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W set64.

Definition CopyNeeded fuel m pre o n :=
  forall k ws u, fuel = Datatypes.S k ->
    piNStrLow o = false ->
    invoke P (exec P k) "pool_copy0" [o;n] (State m (localsInit [pre;o;n])) = Ok (ws,u) ->
    AguaLPendingPromoteCopy.LiveRows m.

Lemma prepared x fuel m pre o n k ready :
  PoolSmall m -> CopyNeeded fuel m pre o n -> fuel = Datatypes.S k ->
  PiNStrCopyReady P (exec P k) (State m (localsInit [pre;o;n])) ready ->
  Opened x m -> Opened x (heap ready).
Proof.
  intros Small Need Depth Copy Before. destruct Copy as [Low|ws u High Taken].
  - exact Before.
  - exact (AguaLPendingPromoteSlices.copy x k (State m (localsInit [pre;o;n])) o n ws u
      (conj Small (Need k ws u Depth High Taken)) Taken Before).
Qed.

Theorem string_call x fuel pre o n s replies t :
  PoolSmall (heap s) -> CopyNeeded fuel (heap s) pre o n ->
  invoke P (exec P fuel) "pi_nstr" [pre;o;n] s = Ok (replies,t) ->
  Opened x (heap s) -> Opened x (heap t).
Proof.
  intros Small Need Run Before.
  destruct (pi_nstr_literal_success P fuel s pre o n replies t string_code Run)
    as (_ & k & ready & saved & values & after & Depth & Copied &
        [Load _ Call Room] & _ & _ & _ & Last).
  rewrite Last. exact (AguaLPendingPromoteBracket.bracket x Text k
    [locals ready 0;locals ready 1;locals ready 2] (heap ready)
    (piNStrCleared ready saved) values after saved Load eq_refl Call Room
    (prepared x fuel (heap s) pre o n k ready Small Need Depth Copied Before)).
Qed.
End AguaLPendingPromoteString.
