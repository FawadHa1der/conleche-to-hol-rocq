(** Simultaneous least fixed points of set-valued families.
    Source: SetTheory/Derive/LfpTuple.lean at UPSTREAM.lock.json.
    A V-valued fibre bound is selected instead of selecting a meta-level
    tuple. rawFibre_from_closed proves agreement with separation from ANY
    closed tuple, including upstream's chosen tuple. This needs no extra
    choice principle on the function type nat -> V. *)
From Stdlib Require Import Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family.
Unset Implicit Arguments.
Module Tuples.
Module F := Families.
Section Derived.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Local Notation "x ∈ y" := (P.mem C x y) (at level 50).
Local Notation E := (P.empty C M).
Local Notation "'ap'" := (P.app C M).

Definition InTupleSpace w k (is x : nat -> V) := forall m, m < k -> x m ∈ F.famSpace C M w (is m).
Definition InTupleSpaceU w k (is x : nat -> V) := forall m, m < k ->
  x m ∈ F.famSpaceIn C M (@typeU V (fromCore C M H) w) (is m).
Lemma InTupleSpace_toU : forall w k is x, InTupleSpace w k is x -> InTupleSpaceU w k is x.
Proof. intros w k is x hx m hm; apply (F.famSpace_subset_typeU C M H); exact (hx m hm). Qed.
Definition TupleLe k (is x y : nat -> V) := forall m, m < k -> F.FamLe C M (is m) (x m) (y m).
Lemma TupleLe_refl : forall k is x, TupleLe k is x x.
Proof. intros k is x m hm; apply F.FamLe_refl. Qed.
Lemma TupleLe_trans : forall k is x y z, TupleLe k is x y -> TupleLe k is y z -> TupleLe k is x z.
Proof. intros k is x y z hxy hyz m hm; eapply F.FamLe_trans; eauto. Qed.
Definition IsClosedTuple w k is (phi : (nat -> V) -> nat -> V) x :=
  InTupleSpace w k is x /\ TupleLe k is (phi x) x.
Definition MonoTuple w k is (phi : (nat -> V) -> nat -> V) :=
  forall x y, InTupleSpace w k is x -> InTupleSpace w k is y -> TupleLe k is x y -> TupleLe k is (phi x) (phi y).
Definition MapsTuple w k is (phi : (nat -> V) -> nat -> V) :=
  forall x, InTupleSpace w k is x -> InTupleSpace w k is (phi x).
Definition rawFibre w k is phi m i :=
  P.sep C M (P.select M (fun b => exists l, IsClosedTuple w k is phi l /\ b = ap (l m) i))
    (fun x => forall l, IsClosedTuple w k is phi l -> x ∈ ap (l m) i).
Lemma rawFibre_spec : forall w k is phi,
  (exists l, IsClosedTuple w k is phi l) -> forall m i x,
  x ∈ rawFibre w k is phi m i <-> forall l, IsClosedTuple w k is phi l -> x ∈ ap (l m) i.
Proof.
  intros w k is phi hex m i x; unfold rawFibre; rewrite (P.mem_sep M H); split; [tauto|].
  intro hx; split; [|exact hx].
  assert (he : exists b, exists l, IsClosedTuple w k is phi l /\ b = ap (l m) i).
  { destruct hex as [l hl]; exists (ap (l m) i),l; auto. }
  destruct (P.select_spec M _ he) as [l [hl heq]]. rewrite heq; exact (hx l hl).
Qed.
Lemma rawFibre_from_closed : forall w k is phi l, IsClosedTuple w k is phi l -> forall m i,
  rawFibre w k is phi m i = P.sep C M (ap (l m) i)
    (fun x => forall y, IsClosedTuple w k is phi y -> x ∈ ap (y m) i).
Proof.
  intros w k is phi l hl m i; apply (P.ext H); intro x.
  rewrite (rawFibre_spec w k is phi (ex_intro _ l hl)), (P.mem_sep M H); split; [intro hx; split; [apply hx; exact hl|exact hx]|tauto].
Qed.
Definition lfpTuple w k is phi m :=
  if P.decide M (exists l, IsClosedTuple w k is phi l) then
    F.famOf C M (fun i => F.dropTo C M (F.strictU C M w) (rawFibre w k is phi m i)) (is m)
  else F.famOf C M (fun _ => E) (is m).
Lemma lfpTuple_of_not : forall w k is phi,
  (~ exists l, IsClosedTuple w k is phi l) -> forall m,
  lfpTuple w k is phi m = F.famOf C M (fun _ => E) (is m).
Proof.
  intros w k is phi hn m; unfold lfpTuple; destruct (P.decide M (exists l, IsClosedTuple w k is phi l)); tauto.
Qed.
Lemma lfpTuple_from_closed : forall w k is phi l, IsClosedTuple w k is phi l -> forall m,
  lfpTuple w k is phi m =
  F.famOf C M (fun i => F.dropTo C M (F.strictU C M w)
    (P.sep C M (ap (l m) i) (fun x => forall y, IsClosedTuple w k is phi y -> x ∈ ap (y m) i))) (is m).
Proof.
  intros w k is phi l hl m; unfold lfpTuple.
  destruct (P.decide M (exists l, IsClosedTuple w k is phi l)) as [he|hn].
  - apply (F.famOf_congr C M H); intros i hi; now rewrite (rawFibre_from_closed w k is phi l hl).
  - exfalso; apply hn; exists l; exact hl.
Qed.
Lemma forall_of_mem_app_lfpTuple : forall w k is phi,
  (exists l, IsClosedTuple w k is phi l) -> forall m i x,
  i ∈ is m -> x ∈ ap (lfpTuple w k is phi m) i ->
  forall y, IsClosedTuple w k is phi y -> x ∈ ap (y m) i.
Proof.
  intros w k is phi hex m i x hi hx; unfold lfpTuple in hx.
  destruct (P.decide M (exists l, IsClosedTuple w k is phi l)); [|contradiction].
  rewrite (F.app_famOf C M H) in hx; [|exact hi].
  apply (F.dropTo_subset C M H) in hx.
  exact (proj1 (rawFibre_spec w k is phi hex m i x) hx).
Qed.
Lemma subset_app_lfpTuple : forall w k is phi,
  (exists l, IsClosedTuple w k is phi l) -> forall m i y,
  m < k -> i ∈ is m -> y ∈ F.strictU C M w ->
  (forall x, IsClosedTuple w k is phi x -> F.Subset C y (ap (x m) i)) ->
  F.Subset C y (ap (lfpTuple w k is phi m) i).
Proof.
  intros w k is phi [l hl] m i y hm hi hy hsub.
  rewrite (lfpTuple_from_closed w k is phi l hl), (F.app_famOf C M H); [|exact hi].
  eapply (F.subset_dropTo C M).
  - apply (F.strictU_dropClosed C M H).
  - exact (F.famSpace_app C M H w (is m) (l m) i (proj1 hl m hm) hi).
  - apply (F.sep_subset C M H).
  - exact hy.
  - intros x hx; apply (P.mem_sep M H); split; [exact (hsub l hl x hx)|].
    intros z hz; exact (hsub z hz x hx).
Qed.
Lemma lfpTuple_le : forall w k is phi x, IsClosedTuple w k is phi x -> TupleLe k is (lfpTuple w k is phi) x.
Proof.
  intros w k is phi x hx m hm i hi z hz.
  exact (forall_of_mem_app_lfpTuple w k is phi (ex_intro _ x hx) m i z hi hz x hx).
Qed.
Lemma lfpTuple_mem : forall w k is phi, InTupleSpace w k is (lfpTuple w k is phi).
Proof.
  intros w k is phi m hm; unfold lfpTuple; destruct (P.decide M (exists l, IsClosedTuple w k is phi l));
    apply (F.famOf_mem_famSpace C M H); intros; [apply (F.dropTo_mem C M)|]; apply (F.empty_mem_strictU C M H).
Qed.
Lemma lfpTuple_closed : forall w k is phi,
  (exists l, IsClosedTuple w k is phi l) -> MonoTuple w k is phi -> MapsTuple w k is phi ->
  TupleLe k is (phi (lfpTuple w k is phi)) (lfpTuple w k is phi).
Proof.
  intros w k is phi hex hmono hmaps m hm i hi; apply subset_app_lfpTuple; auto.
  - eapply (F.famSpace_app C M H); [apply hmaps; [apply lfpTuple_mem|exact hm]|exact hi].
  - intros x hx; eapply (F.subset_trans C).
    + exact (hmono _ x (lfpTuple_mem w k is phi) (proj1 hx) (lfpTuple_le w k is phi x hx) m hm i hi).
    + exact (proj2 hx m hm i hi).
Qed.
Lemma lfpTuple_fixed : forall w k is phi,
  (exists l, IsClosedTuple w k is phi l) -> MonoTuple w k is phi -> MapsTuple w k is phi ->
  TupleLe k is (lfpTuple w k is phi) (phi (lfpTuple w k is phi)).
Proof.
  intros w k is phi hex hmono hmaps; apply lfpTuple_le; split.
  - apply hmaps; apply lfpTuple_mem.
  - apply hmono; [apply hmaps; apply lfpTuple_mem|apply lfpTuple_mem|apply lfpTuple_closed; assumption].
Qed.
Lemma app_lfpTuple_eq : forall w k is phi,
  (exists l, IsClosedTuple w k is phi l) -> MonoTuple w k is phi -> MapsTuple w k is phi ->
  forall m i, m < k -> i ∈ is m -> ap (phi (lfpTuple w k is phi) m) i = ap (lfpTuple w k is phi m) i.
Proof.
  intros w k is phi hex hmono hmaps m i hm hi; apply (F.subset_antisymm C H).
  - exact (lfpTuple_closed w k is phi hex hmono hmaps m hm i hi).
  - exact (lfpTuple_fixed w k is phi hex hmono hmaps m hm i hi).
Qed.
Lemma lfpTuple_eq : forall w k is phi,
  (exists l, IsClosedTuple w k is phi l) -> MonoTuple w k is phi -> MapsTuple w k is phi ->
  forall m, m < k -> phi (lfpTuple w k is phi) m = lfpTuple w k is phi m.
Proof.
  intros w k is phi hex hmono hmaps m hm.
  eapply (F.famSpaceIn_ext C M H).
  - exact (hmaps _ (lfpTuple_mem w k is phi) m hm).
  - exact (lfpTuple_mem w k is phi m hm).
  - intros i hi; apply app_lfpTuple_eq; assumption.
Qed.
Definition sepTuple w k is phi (pred : nat -> V -> V -> Prop) m :=
  F.famOf C M (fun i => F.dropTo C M (F.strictU C M w)
    (P.sep C M (ap (lfpTuple w k is phi m) i) (pred m i))) (is m).
Lemma sepTuple_mem : forall w k is phi pred, InTupleSpace w k is (sepTuple w k is phi pred).
Proof.
  intros w k is phi pred m hm; apply (F.famOf_mem_famSpace C M H).
  intros; apply (F.dropTo_mem C M); apply (F.empty_mem_strictU C M H).
Qed.
Lemma mem_app_sepTuple_imp : forall w k is phi pred m i y, i ∈ is m ->
  y ∈ ap (sepTuple w k is phi pred m) i -> y ∈ ap (lfpTuple w k is phi m) i /\ pred m i y.
Proof.
  intros w k is phi pred m i y hi hy; unfold sepTuple in hy.
  rewrite (F.app_famOf C M H) in hy; [|exact hi].
  apply (F.dropTo_subset C M H) in hy; now apply (P.mem_sep M H) in hy.
Qed.
Lemma sepTuple_le : forall w k is phi pred, TupleLe k is (sepTuple w k is phi pred) (lfpTuple w k is phi).
Proof. intros w k is phi pred m hm i hi y hy; exact (proj1 (mem_app_sepTuple_imp w k is phi pred m i y hi hy)). Qed.
Lemma lfpTuple_induction : forall w k is phi,
  (exists l, IsClosedTuple w k is phi l) -> MonoTuple w k is phi -> MapsTuple w k is phi ->
  forall pred, (forall m, m < k -> forall i, i ∈ is m -> forall x,
    x ∈ ap (phi (sepTuple w k is phi pred) m) i -> pred m i x) ->
  forall m, m < k -> forall i, i ∈ is m -> forall x, x ∈ ap (lfpTuple w k is phi m) i -> pred m i x.
Proof.
  intros w k is phi hex hmono hmaps pred hpred.
  assert (hs : IsClosedTuple w k is phi (sepTuple w k is phi pred)).
  { split; [apply sepTuple_mem|]. intros m hm i hi; unfold sepTuple at 2.
    rewrite (F.app_famOf C M H); [|exact hi].
    eapply (F.subset_dropTo C M).
    - apply (F.strictU_dropClosed C M H).
    - exact (F.famSpace_app C M H w (is m) (lfpTuple w k is phi m) i (lfpTuple_mem w k is phi m hm) hi).
    - apply (F.sep_subset C M H).
    - exact (F.famSpace_app C M H w (is m) (phi (sepTuple w k is phi pred) m) i
        (hmaps _ (sepTuple_mem w k is phi pred) m hm) hi).
    - intros y hy; apply (P.mem_sep M H); split; [|exact (hpred m hm i hi y hy)].
      apply (lfpTuple_closed w k is phi hex hmono hmaps m hm i hi).
      exact (hmono _ _ (sepTuple_mem w k is phi pred) (lfpTuple_mem w k is phi)
        (sepTuple_le w k is phi pred) m hm i hi y hy). }
  intros m hm i hi x hx.
  exact (proj2 (mem_app_sepTuple_imp w k is phi pred m i x hi (lfpTuple_le w k is phi _ hs m hm i hi x hx))).
Qed.
Lemma isClosedTuple_congr : forall w k is is' phi phi',
  (forall m, m < k -> is m = is' m) ->
  (forall x, InTupleSpace w k is x -> forall m, m < k -> phi x m = phi' x m) ->
  forall x, IsClosedTuple w k is phi x <-> IsClosedTuple w k is' phi' x.
Proof.
  intros w k is is' phi phi' his hp x.
  assert (hsp : InTupleSpace w k is x <-> InTupleSpace w k is' x).
  { split; intros hx m hm; [rewrite <- (his m hm)|rewrite (his m hm)]; exact (hx m hm). }
  split; intros [hx hle]; split.
  - apply hsp; exact hx.
  - intros m hm; rewrite <- (his m hm), <- (hp x hx m hm); exact (hle m hm).
  - apply hsp; exact hx.
  - intros m hm; rewrite (his m hm), (hp x (proj2 hsp hx) m hm); exact (hle m hm).
Qed.
Lemma lfpTuple_congr : forall w k is is' phi phi',
  (forall m, m < k -> is m = is' m) ->
  (forall x, InTupleSpace w k is x -> forall m, m < k -> phi x m = phi' x m) ->
  forall m, m < k -> lfpTuple w k is phi m = lfpTuple w k is' phi' m.
Proof.
  intros w k is is' phi phi' his hp m hm.
  pose proof (isClosedTuple_congr w k is is' phi phi' his hp) as hc.
  assert (hex : (exists l, IsClosedTuple w k is phi l) <-> exists l, IsClosedTuple w k is' phi' l).
  { split; intros [l hl]; exists l; apply hc; exact hl. }
  unfold lfpTuple; destruct (P.decide M (exists l, IsClosedTuple w k is phi l)) as [he|hn];
    destruct (P.decide M (exists l, IsClosedTuple w k is' phi' l)) as [he'|hn']; try tauto.
  - rewrite (his m hm); apply (F.famOf_congr C M H); intros i hi; f_equal; apply (P.ext H); intro x.
    rewrite (rawFibre_spec w k is phi he), (rawFibre_spec w k is' phi' he'); split; intros hx l hl; apply hx; apply hc; exact hl.
  - now rewrite (his m hm).
Qed.
End Derived.
End Tuples.
Print Assumptions Tuples.lfpTuple_from_closed.
Print Assumptions Tuples.lfpTuple_induction.
Print Assumptions Tuples.lfpTuple_congr.
