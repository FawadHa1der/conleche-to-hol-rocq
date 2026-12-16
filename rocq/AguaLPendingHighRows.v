(** Only actual rows of the scratch list and literal tables carry pool
    obligations. A persistent insertion leaves both scratch rows unchanged.
    A scratch insertion adds at most one row at the former counter. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaStoreReadFrame AguaLArenaPool AguaLPendingPinPushes AguaLPendingPinWrites
  AguaCheckerSourceProgram AguaLPendingPinFootprint AguaLPendingPinResidual AguaLPendingPinRecord
  AguaLPendingWorkerScratchRecord AguaLPendingWorkerScratchWrites
  AguaLPendingWorkerPoolPayload.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaStoreReadFrame AguaLArenaPool AguaLPendingPinPushes AguaLPendingPinWrites.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingHighRows.
Local Notation P := AguaCheckerSourceProgram.

Module H := AguaLPendingWorkerPoolPayload.
Module F := AguaLPendingPinFootprint.
Module S := AguaLPendingWorkerScratchRecord.
Module Low := AguaLPendingPinRecord.

Definition Inside m o n := 0 < U n -> U o + U n <= U (poolTop m).
Definition Same c m t :=
  count (constructorSchema c) t (W 1) = count (constructorSchema c) m (W 1) /\
  forall i j, field (constructorSchema c) t (W 1) i j =
              field (constructorSchema c) m (W 1) i j.
Definition Rows m t := Same CLevels m t /\ Same CLit m t.
Definition NoChange m t := Rows m t /\ poolTop t = poolTop m.
Definition Family c := c = CLevels \/ c = CLit.

Local Opaque AguaCheckerSourceProgram exec invoke W U.
Lemma same_frame c m t : StoreReadFrame (constructorSchema c) m t -> Same c m t.
Proof.
  intro Frame. split.
  - exact (read_frame_count _ _ _ Frame (W 1) eq_refl).
  - intros i j. exact (read_framed_field _ _ _ _ _ _ Frame).
Qed.
Lemma other c d m t : Footprint c m t -> c <> d -> Same d m t.
Proof. intros Step Diff. exact (same_frame _ _ _ (F.other _ _ _ _ Step Diff)). Qed.
Lemma through c m t j k :
  Same c m t -> U (poolTop m) <= U (poolTop t) ->
  H.Fits m c j k -> H.Fits t c j k.
Proof.
  intros [Count Fields] Top Before i Live.
  rewrite Count in Live. cbv zeta. rewrite !Fields.
  intro Nonempty. exact (Z.le_trans _ _ _ (Before i Live Nonempty) Top).
Qed.
Lemma carry m t :
  Rows m t -> U (poolTop m) <= U (poolTop t) -> H.Bounded m -> H.Bounded t.
Proof.
  intros [L V] Top [Lists Lits].
  exact (conj (through _ _ _ _ _ L Top Lists) (through _ _ _ _ _ V Top Lits)).
Qed.
Lemma keep m t : NoChange m t -> H.Bounded m -> H.Bounded t.
Proof. intros [Old Top]. apply (carry _ _ Old). rewrite Top; apply Z.le_refl. Qed.

Lemma append c m t vs j k :
  S.Added c m t vs -> poolTop t = poolTop m ->
  U (W j) < U (recordWidth (constructorSchema c)) ->
  U (W k) < U (recordWidth (constructorSchema c)) ->
  Inside m (getD (W 0) vs (U (W j))) (getD (W 0) vs (U (W k))) ->
  H.Fits m c j k -> H.Fits t c j k.
Proof.
  intros [Change Old New _ _] Top J K Fit Before i Index. cbv zeta. rewrite Top.
  change (U i < S.high c t) in Index.
  destruct (Z_lt_ge_dec (U i) (S.high c m)) as [Live|Extra].
  - rewrite (Old i _ Live J),(Old i _ Live K). exact (Before i Live).
  - assert (Eq : i = count (constructorSchema c) m (W 1)).
    { apply U_injective. change (U i = S.high c m). lia. }
    subst i. rewrite (New _ J),(New _ K). exact Fit.
Qed.

Lemma persistent c k o n h j s vs t :
  Family c ->
  invoke P (exec P k) (procedure c) [W 0;o;n;h;j] s = Ok (vs,t) ->
  H.Bounded (heap s) -> H.Bounded (heap t).
Proof.
  intros FamilyC Run.
  assert (CoveredC : Covered c) by
    (destruct FamilyC as [Eq|Eq]; subst c; [right|left]; reflexivity).
  pose proof (AguaLPendingPinPushes.frame c _ _ _ _ _ Run) as Frame.
  destruct (AguaLPendingPinWrites.actual c k [o;n;h;j] s vs t
    (AguaLPendingPinResidual.writes c CoveredC) Run) as [_ _ _ Count Fields].
  assert (Keep : Same c (heap s) (heap t)) by exact (conj Count Fields).
  apply (keep (heap s) (heap t)). split; [|exact (F.top _ _ _ Frame)].
  destruct FamilyC as [Eq|Eq]; subst c.
  - exact (conj Keep (other CLevels CLit _ _ Frame ltac:(discriminate))).
  - exact (conj (other CLit CLevels _ _ Frame ltac:(discriminate)) Keep).
Qed.

Lemma scratch c k o n h j s vs t :
  Family c ->
  invoke P (exec P k) (procedure c) [W 1;o;n;h;j] s = Ok (vs,t) ->
  Inside (heap s) o n -> H.Bounded (heap s) -> H.Bounded (heap t).
Proof.
  intros FamilyC Run Fresh [Lists Lits].
  assert (CoveredC : Covered c) by
    (destruct FamilyC as [Eq|Eq]; subst c; [right|left]; reflexivity).
  pose proof (AguaLPendingPinPushes.frame c _ _ _ _ _ Run) as Frame.
  pose proof (F.top _ _ _ Frame) as Top.
  pose proof (S.actual c k [o;n;h;j] s vs t
    (AguaLPendingWorkerScratchWrites.writes c CoveredC) Run) as New.
  assert (Grew : U (poolTop (heap s)) <= U (poolTop (heap t))) by (rewrite Top; apply Z.le_refl).
  destruct FamilyC as [Eq|Eq]; subst c; split.
  - exact (append CLevels _ _ _ 0 1 New Top eq_refl eq_refl Fresh Lists).
  - exact (through CLit _ _ _ _ (other CLevels CLit _ _ Frame ltac:(discriminate)) Grew Lits).
  - exact (through CLevels _ _ _ _ (other CLit CLevels _ _ Frame ltac:(discriminate)) Grew Lists).
  - exact (append CLit _ _ _ 1 2 New Top eq_refl eq_refl Fresh Lits).
Qed.
End AguaLPendingHighRows.
