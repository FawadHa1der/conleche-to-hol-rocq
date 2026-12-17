(** Handles built by lp_substl are either small, or allocation-derived
    trees whose internal nodes have non-parameter tags. In particular
    payload words are never taken to be valid tags by mere alignment. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet
  AguaLTemporaryLevelCode AguaLTemporaryLevelGeometry AguaLTemporaryLevelMemory
  AguaLTemporaryLevelRecord AguaLProtectedArray AguaLProtectedControlCell
  AguaLPendingWorkerGraphCode AguaLPendingParamRead AguaCheckerSourcePart028
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet
  AguaLTemporaryLevelCode AguaLTemporaryLevelGeometry AguaLTemporaryLevelMemory
  AguaLTemporaryLevelRecord AguaLProtectedArray AguaLProtectedControlCell.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempHandles.
Local Notation P := AguaCheckerSourceProgram.
Module T := AguaLPendingParamRead.

Definition Low h := U h < 4294967296.
Definition top m := readWord m (tier0 1) (W 192).
Definition Preserved m t :=
  U (top m) <= U (top t) /\ TemporaryLevelPrefix m t (top m).
Inductive Handle (m:mem) : word -> Prop :=
| Small h : Low h -> Handle m h
| Triple h tag a b : TemporaryLevelRecord m h tag a b ->
    tag <> W 4 -> Handle m a -> Handle m b -> Handle m h.

Definition interning f := String.eqb f "lv_intern" || String.eqb f "lv_node" ||
  AguaLPendingWorkerGraphCode.hidden f.
Lemma arrays : ArrayClosed 192 interning P.
Proof. apply array_program_closed. vm_compute. reflexivity. Qed.
Lemma counter : ControlClosed (W 192) interning P.
Proof. apply control_program_closed. vm_compute. reflexivity. Qed.
Lemma maker : lookup P "lh_mk" = Some exactTemporaryLevelAlloc.
Proof. change (lookup P "lh_mk" = Some AguaCheckerSourceFn0911). reflexivity. Qed.
Lemma zero : Low (W 0). Proof. unfold Low. change (0 < 4294967296). lia. Qed.
Local Opaque AguaCheckerSourceProgram U W add sub evalBin invoke exec ld64 X64Words.eqb.

Lemma same m : Preserved m m.
Proof. split;[apply Z.le_refl|intros i _;reflexivity]. Qed.
Lemma trans m u t : Preserved m u -> Preserved u t -> Preserved m t.
Proof.
  intros [A B] [C D]. split;[exact (Z.le_trans _ _ _ A C)|].
  exact (temporary_level_prefix_trans m u t _ _ A B D).
Qed.
Lemma survive m t h : Preserved m t -> Handle m h -> Handle t h.
Proof.
  intros [More Keep] Tree. induction Tree as [h Narrow|h tag a b Row Not A IHA B IHB].
  - exact (Small _ _ Narrow).
  - exact (Triple t h tag a b
      (temporary_level_record_retained m t (top m) h tag a b eq_refl More Keep Row)
      Not IHA IHB).
Qed.
Lemma frame k f values s replies t :
  interning f = true -> invoke P (exec P k) f values s = Ok (replies,t) ->
  Preserved (heap s) (heap t).
Proof.
  intros Allowed Run. split.
  - assert (Eq : top (heap t) = top (heap s)) by
      exact (call_control_preserved (W 192) interning P k f values s replies t counter Allowed Run).
    rewrite Eq. apply Z.le_refl.
  - intros i _. unfold readWord. now rewrite
      (call_array_preserved 192 interning P k f values s replies t arrays Allowed Run (tier0 192) eq_refl).
Qed.
Lemma allocate k s tag a b values t :
  tag <> W 4 -> Handle (heap s) a -> Handle (heap s) b ->
  invoke P (exec P k) "lh_mk" [tag;a;b] s = Ok (values,t) ->
  Preserved (heap s) (heap t) /\ Handle (heap t) (hd (W 0) values).
Proof.
  intros Different Left Right Run.
  destruct (temporary_level_allocated P k s tag a b values t maker Run)
    as (_ & _ & Prefix & Size & h & Eq & Row).
  assert (Kept : Preserved (heap s) (heap t)).
  { split;[unfold top;lia|exact Prefix]. }
  subst values. split;[exact Kept|].
  exact (Triple _ _ _ _ _ Row Different (survive _ _ _ Kept Left) (survive _ _ _ Kept Right)).
Qed.

Lemma low_branch m h : Low h ->
  evalC T.high (State m (localsInit [h])) = Ok false.
Proof.
  intro Short. change (Ok (negb (X64Words.eqb (evalBin BShr h (W 32)) (W 0))) = Ok false).
  rewrite (arena_handle_low h Short),X64Words.eqb_refl. reflexivity.
Qed.
Theorem not_param m h x : Handle m h -> T.Temp m h x -> False.
Proof.
  intros Valid (High & _ & Read & _).
  destruct Valid as [h Narrow|h tag a b Row Diff _ _].
  - rewrite (low_branch m h Narrow) in High. discriminate High.
  - destruct Row as (i & SmallIndex & Eq & _ & Tag & _).
    unfold T.start in Read. rewrite Eq,(temporary_handle_decode i SmallIndex) in Read.
    pose proof (front_id_ld64 _ _ _ _ Read) as Same. apply Diff.
    exact (eq_trans (eq_sym Tag) Same).
Qed.
End AguaLPendingTempHandles.
Print Assumptions AguaLPendingTempHandles.not_param AguaLPendingTempHandles.allocate.
