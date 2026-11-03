(** Group sections and Bekić equality for least tuples.
    Source: SetModel/Access.lean (MixGroup). TupleExt is explicit
    meta-level functional extensionality, not a primitive set axiom. *)
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Access.
Unset Implicit Arguments.
Module GroupAccessibility.
Module A := Accessibility.
Module F := Families.
Module T := Tuples.
Section Derived.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Local Notation "x ∈ y" := (P.mem C x y) (at level 50).
Local Notation "'ap'" := (P.app C M).
Definition mixT (group : nat -> Prop) (c y : nat -> V) := fun m => if P.decide M (group m) then y m else c m.
Lemma mixT_mem : forall w k is group c y, T.InTupleSpace C M w k is c -> T.InTupleSpace C M w k is y ->
  T.InTupleSpace C M w k is (mixT group c y).
Proof. intros w k is group c y hc hy m hm; unfold mixT; destruct (P.decide M (group m)); [apply hy|apply hc]; exact hm. Qed.
Lemma mixT_le : forall k is group c y y', T.TupleLe C M k is y y' -> T.TupleLe C M k is (mixT group c y) (mixT group c y').
Proof. intros k is group c y y' hle m hm; unfold mixT; destruct (P.decide M (group m)); [apply hle; exact hm|apply F.FamLe_refl]. Qed.
Lemma mixT_monoTuple : forall w k is phi group c, T.MonoTuple C M w k is phi -> T.InTupleSpace C M w k is c ->
  T.MonoTuple C M w k is (fun y => phi (mixT group c y)).
Proof. intros w k is phi group c hp hc x y hx hy hxy; apply hp; [apply mixT_mem|apply mixT_mem|apply mixT_le]; assumption. Qed.
Lemma mixT_mapsTuple : forall w k is phi group c, T.MapsTuple C M w k is phi -> T.InTupleSpace C M w k is c ->
  T.MapsTuple C M w k is (fun y => phi (mixT group c y)).
Proof. intros w k is phi group c hp hc y hy; apply hp; apply mixT_mem; assumption. Qed.
Lemma accTuple_mixT : forall w k is phi group a c, A.AccTuple C M w k is k is phi a -> T.InTupleSpace C M w k is c ->
  A.AccTuple C M w k is k is (fun y => phi (mixT group c y)) a.
Proof.
  intros w k is phi group a c hacc hc y hy m hm i hi x hx.
  destruct (hacc _ (mixT_mem w k is group c y hc hy) m hm i hi x hx) as [b [g [hb [hg hs]]]].
  exists (P.sep C M b (fun j => group (fst (g j)))),g; split.
  - eapply (F.subset_trans C); [apply (F.sep_subset C M H)|exact hb].
  - split.
    + intros j hj; apply (P.mem_sep M H) in hj as [hjb hgroup]; pose proof (hg j hjb) as ht.
      unfold A.InTup,mixT in ht; destruct (P.decide M (group (fst (g j)))); [exact ht|contradiction].
    + intros y' hy' h'; apply (hs _ (mixT_mem w k is group c y' hc hy')); intros j hj.
      pose proof (hg j hj) as ht; unfold A.InTup,mixT in ht |- *; destruct (P.decide M (group (fst (g j)))) as [hgroup|hn].
      * apply h'; apply (P.mem_sep M H); auto.
      * exact ht.
Qed.
Context (TupleExt : forall f g : nat -> V, (forall n, f n = g n) -> f = g).
Lemma mixT_self : forall group c, mixT group c c = c.
Proof. intros group c; apply TupleExt; intro m; unfold mixT; destruct (P.decide M (group m)); reflexivity. Qed.
Lemma mixT_isClosed : forall w k is phi group,
  (exists l, T.IsClosedTuple C M w k is phi l) -> T.MonoTuple C M w k is phi -> T.MapsTuple C M w k is phi ->
  T.IsClosedTuple C M w k is (fun y => phi (mixT group (T.lfpTuple C M w k is phi) y)) (T.lfpTuple C M w k is phi).
Proof.
  intros w k is phi group he hm hp; split; [apply (T.lfpTuple_mem C M H)|].
  rewrite mixT_self; exact (T.lfpTuple_closed C M H w k is phi he hm hp).
Qed.
Lemma mixed_closed : forall w k is phi group c l, T.MonoTuple C M w k is phi ->
  T.InTupleSpace C M w k is c -> T.InTupleSpace C M w k is l -> T.TupleLe C M k is l c ->
  T.TupleLe C M k is (phi c) c -> T.TupleLe C M k is (phi (mixT group c l)) l ->
  T.IsClosedTuple C M w k is phi (mixT group c l).
Proof.
  intros w k is phi group c l hm hc hl hlc hcc hlcl; split; [apply mixT_mem; assumption|].
  intros m hmk; unfold mixT at 2; destruct (P.decide M (group m)) as [hgroup|hn].
  - exact (hlcl m hmk).
  - eapply (F.FamLe_trans C M).
    + apply (hm _ c (mixT_mem w k is group c l hc hl) hc); [|exact hmk].
      intros n hn'; unfold mixT; destruct (P.decide M (group n)); [apply hlc; exact hn'|apply F.FamLe_refl].
    + exact (hcc m hmk).
Qed.
Lemma lfpTuple_mixT : forall w k is phi group,
  (exists l, T.IsClosedTuple C M w k is phi l) -> T.MonoTuple C M w k is phi -> T.MapsTuple C M w k is phi ->
  forall m, m < k -> group m ->
  T.lfpTuple C M w k is (fun y => phi (mixT group (T.lfpTuple C M w k is phi) y)) m = T.lfpTuple C M w k is phi m.
Proof.
  intros w k is phi group he hm hp m hmk hgroup.
  set (c := T.lfpTuple C M w k is phi).
  set (psi := fun y => phi (mixT group c y)).
  set (l := T.lfpTuple C M w k is psi).
  assert (hc : T.InTupleSpace C M w k is c) by (apply (T.lfpTuple_mem C M H)).
  assert (hl : T.InTupleSpace C M w k is l) by (apply (T.lfpTuple_mem C M H)).
  assert (hclosed : T.IsClosedTuple C M w k is psi c) by (apply mixT_isClosed; assumption).
  assert (hmono : T.MonoTuple C M w k is psi) by (apply mixT_monoTuple; assumption).
  assert (hmaps : T.MapsTuple C M w k is psi) by (apply mixT_mapsTuple; assumption).
  assert (hlc : T.TupleLe C M k is l c) by (apply (T.lfpTuple_le C M H w k is psi c hclosed)).
  assert (hmix : T.IsClosedTuple C M w k is phi (mixT group c l)).
  { apply mixed_closed; try assumption.
    - exact (T.lfpTuple_closed C M H w k is phi he hm hp).
    - exact (T.lfpTuple_closed C M H w k is psi (ex_intro _ c hclosed) hmono hmaps). }
  assert (hcl : T.TupleLe C M k is c (mixT group c l)) by (apply (T.lfpTuple_le C M H w k is phi _ hmix)).
  apply (F.famSpaceIn_ext C M H (F.strictU C M w) (is m) (l m) (c m) (hl m hmk) (hc m hmk)).
  intros i hi; apply (F.subset_antisymm C H); [exact (hlc m hmk i hi)|].
  pose proof (hcl m hmk i hi) as ht; unfold mixT in ht; destruct (P.decide M (group m)); [exact ht|contradiction].
Qed.
End Derived.
End GroupAccessibility.
Print Assumptions GroupAccessibility.lfpTuple_mixT.
