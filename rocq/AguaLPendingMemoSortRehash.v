(** Copying live entries while doubling the memo table preserves the
    source interpretation of every zero-second-key value. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLFrontIdGet AguaLArenaMemoLayout AguaLPendingWorkerGraphEffects
  AguaLPendingMemoSortHits AguaLPendingMemoSortRows AguaLPendingMemoSortProgram AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLFrontIdGet AguaLArenaMemoLayout AguaLPendingWorkerGraphEffects
  AguaLPendingMemoSortRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingMemoSortRehash.
Local Notation P := AguaCheckerSourceProgram.
Module B := AguaLPendingMemoSortProgram.
Local Opaque AguaCheckerSourceProgram W U add mul ld64 run exec invoke set64 X64Words.eqb.
Definition Kept s t :=
  locals t 6 = locals s 6 /\ locals t 8 = locals s 8 /\ locals t 2 = locals s 2.
Definition Ready source s := Rows source (locals s 6) (heap s).
Definition Stable source s t := Kept s t /\ Ready source t.
Lemma trans source s t u : Kept s t -> Stable source t u -> Stable source s u.
Proof.
  intros (X & Y & Z) [(A & D & E) After]. split;[|exact After].
  exact (conj (eq_trans A X) (conj (eq_trans D Y) (eq_trans E Z))).
Qed.
Lemma identity source s : Ready source s -> Stable source s s.
Proof. intros Before. split;[repeat split|exact Before]. Qed.
Lemma write k e f s t j n v : B.runs k (St64 53 e f) s t ->
  evalE e s = Ok (pos j n) -> evalE f s = Ok v ->
  locals t = locals s /\ Put (heap s) (heap t) j n v.
Proof.
  intros Run I V. destruct (B.store _ _ _ _ _ _ Run) as (i & x & EI & EV & Bound & Last).
  rewrite I in EI. rewrite V in EV. injection EI as Index. injection EV as Value.
  subst i x t. exact (conj eq_refl (conj eq_refl Bound)).
Qed.
Lemma live s c :
  evalC (CAnd (Compare Eq (Ld64 53 (Binary BMul (Var 3) (Const (W 4)))) (Var 6)) c) s = Ok true ->
  cell (heap s) (locals s 3) 0 = locals s 6.
Proof.
  intro Guard. cbn [evalC evalCmp evalE evalBin bind] in Guard.
  destruct (ld64 (heap s) (tier0 53) (mul (locals s 3) (W 4))) as [stamp|err] eqn:Read;
    cbn [bind] in Guard;[|discriminate].
  destruct (X64Words.eqb stamp (locals s 6)) eqn:Match;[|discriminate].
  unfold cell. rewrite base. unfold start. rewrite (front_id_ld64 _ _ _ _ Read).
  exact (proj1 (X64Words.eqb_spec _ _) Match).
Qed.
Lemma copy source k s t :
  B.runs k B.copy s t -> Ready source s ->
  cell (heap s) (locals s 3) 0 = locals s 6 -> Stable source s t.
Proof.
  intros Run Before Live. unfold B.copy in Run.
  destruct (B.seq _ _ _ _ _ Run) as (u1 & Read1 & Next1).
  destruct (B.assign _ _ _ _ _ Read1) as (a & _ & Last). subst u1.
  destruct (B.seq _ _ _ _ _ Next1) as (u2 & Read2 & Next2).
  destruct (B.assign _ _ _ _ _ Read2) as (b & Second & Last). subst u2.
  destruct (B.seq _ _ _ _ _ Next2) as (u3 & Read3 & Next3).
  destruct (B.assign _ _ _ _ _ Read3) as (x & Value & Last). subst u3.
  assert (Read : b = W 0 -> Readable source x).
  { intro Zero. change (ld64 (heap s) (tier0 53) (pos (locals s 3) 2) = Ok b) in Second.
    change (ld64 (heap s) (tier0 53) (pos (locals s 3) 3) = Ok x) in Value.
    rewrite <- (front_id_ld64 _ _ _ _ Value). apply (proj2 (Before (locals s 3)) Live).
    unfold cell. rewrite (front_id_ld64 _ _ _ _ Second). exact Zero. }
  destruct (B.seq _ _ _ _ _ Next3) as (u & Search & Next4).
  destruct (B.search _ _ _ Search) as [Same Keep].
  destruct (B.seq _ _ _ _ _ Next4) as (v & Stamp & Next5).
  destruct (write _ _ _ _ _ (locals u 4) 0 (locals u 6) Stamp
    ltac:(rewrite base;reflexivity) eq_refl) as [V0 A].
  destruct (B.seq _ _ _ _ _ Next5) as (w & Key1 & Next6).
  destruct (write _ _ _ _ _ (locals v 4) 1 (locals v 10) Key1 eq_refl eq_refl) as [V1 D].
  destruct (B.seq _ _ _ _ _ Next6) as (y & Key2 & Next7).
  destruct (write _ _ _ _ _ (locals w 4) 2 (locals w 11) Key2 eq_refl eq_refl) as [V2 E].
  destruct (B.seq _ _ _ _ _ Next7) as (z & Payload & Inc).
  destruct (write _ _ _ _ _ (locals y 4) 3 (locals y 12) Payload eq_refl eq_refl) as [V3 F].
  destruct (B.assign _ _ _ _ _ Inc) as (counter & _ & Last). subst t.
  rewrite V0 in D. rewrite V1,V0 in E. rewrite V2,V1,V0 in F.
  change (heap u = heap s) in Same. rewrite Same,(Keep 6%nat eq_refl) in A.
  rewrite (Keep 11%nat eq_refl) in E. rewrite (Keep 12%nat eq_refl) in F.
  assert (Result : Rows source (locals s 6) (heap z)).
  { refine (install source (locals s 6) (heap s) (heap z) (heap y) (locals u 4)
      (locals u 10) b x Before _ F Read).
    exists (heap v),(heap w). exact (conj A (conj D E)). }
  assert (K : Kept s (setLoc z 5 counter)).
  { unfold Kept. cbn [setLoc locals Nat.eqb]. rewrite V3,V2,V1,V0.
    exact (conj (Keep 6%nat eq_refl) (conj (Keep 8%nat eq_refl) (Keep 2%nat eq_refl))). }
  split;[exact K|]. unfold Ready. rewrite (proj1 K). exact Result.
Qed.
Lemma scan source k s t : B.runs k B.scan s t -> Ready source s -> Stable source s t.
Proof.
  intros Run Before. unfold B.scan in Run. destruct (B.seq _ _ _ _ _ Run) as (u & Select & Inc).
  assert (Middle : Stable source s u).
  { destruct (B.choose _ _ _ _ _ Select) as [[Test Work]|[_ Eq]].
    - exact (copy _ _ _ _ Work Before (live _ _ Test)).
    - subst u. exact (identity _ _ Before). }
  destruct (B.assign _ _ _ _ _ Inc) as (index & _ & Last). subst t. exact Middle.
Qed.
Lemma move source k s t : B.runs k B.move s t -> Ready source s -> Stable source s t.
Proof.
  revert s t. induction k as [|k IH];intros s t Run Before;
    unfold B.runs,B.move in Run;cbn [step] in Run;
    destruct (bind_ok Run) as [value [Test Result]];destruct value;
    [destruct (bind_ok Result) as [[flag u] [Body Rest]];
     pose proof (B.normal 0 B.scan s flag u eq_refl Body) as Eq;subst flag
    |injection Result as Last;subst t;exact (identity _ _ Before)
    |destruct (bind_ok Result) as [[flag u] [Body Rest]];
     pose proof (B.normal (Datatypes.S k) B.scan s flag u eq_refl Body) as Eq;subst flag
    |injection Result as Last;subst t;exact (identity _ _ Before)].
  - change (exec P 0 B.move u = Ok (Normal,t)) in Rest. rewrite exec_zero in Rest. discriminate.
  - change (exec P (Datatypes.S k) B.move u = Ok (Normal,t)) in Rest.
    rewrite exec_unroll in Rest. destruct (scan _ (Datatypes.S k) s u Body Before) as [Keep Rows].
    exact (trans _ _ _ _ Keep (IH u t Rest Rows)).
Qed.
End AguaLPendingMemoSortRehash.
Print Assumptions AguaLPendingMemoSortRehash.move.
