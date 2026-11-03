(** Nested least fixed points preserve bounded accessibility.
    Source: SetModel/Access.lean, Param and MixGroup sections.
    The explicit TupleExt, TreeMeta and SupportMeta are meta-logic,
    matching Lean funext and Classical.choose; P.Ops/P.Laws are unchanged. *)
From Stdlib Require Import Arith.PeanoNat Arith.Compare_dec micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Access AccessReadings.
Unset Implicit Arguments.
Module NestedAccessibility.
Module A := Accessibility.
Module F := Families.
Module T := Tuples.
Module R := AccessibleReadings.
Section Derived.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Local Notation "x ∈ y" := (P.mem C x y) (at level 50).
Local Notation E := (P.empty C M).
Local Notation Pt := (P.pt C M).
Local Notation "'ap'" := (P.app C M).
Definition catT kx (x y : nat -> V) := fun m => if lt_dec m kx then x m else y (m-kx).
Lemma catT_mem : forall w kx ky isx isy x y, T.InTupleSpace C M w kx isx x -> T.InTupleSpace C M w ky isy y ->
  T.InTupleSpace C M w (kx+ky) (catT kx isx isy) (catT kx x y).
Proof. intros w kx ky isx isy x y hx hy m hm; unfold catT; destruct (lt_dec m kx); [apply hx; assumption|apply hy; lia]. Qed.
Lemma inTup_catT : forall kx ky isx isy x y t,
  A.InTup C M (kx+ky) (catT kx isx isy) (catT kx x y) t <->
  (fst t < kx /\ A.InTup C M kx isx x t) \/
  (kx <= fst t /\ A.InTup C M ky isy y (fst t-kx,snd t)).
Proof.
  intros kx ky isx isy x y [m [i z]]; unfold A.InTup,catT; simpl.
  destruct (lt_dec m kx); simpl; intuition lia.
Qed.
Definition lfpP w kx ky isy theta x := T.lfpTuple C M w ky isy (fun y => theta (catT kx x y)).
Lemma AccTuple_section : forall w kx ky ko isx isy iso theta a,
  A.AccTuple C M w (kx+ky) (catT kx isx isy) ko iso theta a ->
  forall x, T.InTupleSpace C M w kx isx x -> A.AccTuple C M w ky isy ko iso (fun y => theta (catT kx x y)) a.
Proof.
  intros w kx ky ko isx isy iso theta a hacc x hx y hy m hm i hi z hz.
  destruct (hacc _ (catT_mem w kx ky isx isy x y hx hy) m hm i hi z hz) as [b [g [hb [hg hs]]]].
  exists (P.sep C M b (fun j => kx <= fst (g j))), (fun j => (fst (g j)-kx,snd (g j))); split.
  - eapply (F.subset_trans C); [apply (F.sep_subset C M H)|exact hb].
  - split.
    + intros j hj; apply (P.mem_sep M H) in hj as [hjb hle].
      pose proof (hg j hjb) as ht; apply inTup_catT in ht as [[hlt _]|[_ ht]]; [lia|exact ht].
    + intros y' hy' h'; apply (hs _ (catT_mem w kx ky isx isy x y' hx hy')); intros j hj.
      apply inTup_catT; pose proof (hg j hj) as ht; apply inTup_catT in ht as [[hlt ht]|[hle ht]].
      * left; auto.
      * right; split; [exact hle|apply h'; apply (P.mem_sep M H); auto].
Qed.
Context (TupleExt : forall f g : nat -> V, (forall n, f n = g n) -> f = g)
  (TreeMeta : P.Meta (A.BT V)) (SupportMeta : P.Meta (V -> nat * (V * V))).
Lemma lfpP_acc : forall w kx ky isx isy theta a,
  (w <> 0 -> a ∈ P.tg C M w) ->
  (forall x y, T.InTupleSpace C M w kx isx x -> T.InTupleSpace C M w ky isy y ->
    T.InTupleSpace C M w ky isy (theta (catT kx x y))) ->
  A.AccTuple C M w (kx+ky) (catT kx isx isy) ky isy theta a ->
  A.AccTuple C M w kx isx ky isy (lfpP w kx ky isy theta) (A.accPaths C M a).
Proof.
  intros w kx ky isx isy theta a ha hmaps hacc.
  assert (hcl : forall x, T.InTupleSpace C M w kx isx x -> exists l, T.IsClosedTuple C M w ky isy (fun y => theta (catT kx x y)) l).
  { intros x hx; apply (A.AccW_closed C M H TupleExt TreeMeta); [exists a; split; [exact ha|apply (AccTuple_section w kx ky ky isx isy isy theta a hacc x hx)]|].
    intros y hy; exact (hmaps x y hx hy). }
  assert (hmono : forall x, T.InTupleSpace C M w kx isx x -> T.MonoTuple C M w ky isy (fun y => theta (catT kx x y))).
  { intros x hx; apply (A.AccTuple_mono C M w ky isy _ a); apply (AccTuple_section w kx ky ky isx isy isy theta a hacc x hx). }
  intros x hx.
  set (pred := fun m i z => exists b (g : V -> nat * (V * V)), F.Subset C b (A.accPaths C M a) /\
    (forall q, q ∈ b -> A.InTup C M kx isx x (g q)) /\
    forall x', T.InTupleSpace C M w kx isx x' -> (forall q, q ∈ b -> A.InTup C M kx isx x' (g q)) -> z ∈ ap (lfpP w kx ky isy theta x' m) i).
  change (forall m, m < ky -> forall i, i ∈ isy m -> forall z, z ∈ ap (lfpP w kx ky isy theta x m) i -> pred m i z).
  apply (T.lfpTuple_induction C M H w ky isy (fun y => theta (catT kx x y)) (hcl x hx) (hmono x hx) (fun y hy => hmaps x y hx hy) pred).
  intros m hm i hi z hz.
  set (s := T.sepTuple C M w ky isy (fun y => theta (catT kx x y)) pred).
  assert (hs : T.InTupleSpace C M w ky isy s) by (apply (T.sepTuple_mem C M H)).
  destruct (hacc _ (catT_mem w kx ky isx isy x s hx hs) m hm i hi z hz) as [b0 [g0 [hb0 [hg0 hs0]]]].
  assert (hsupport : forall j, j ∈ b0 -> exists b (g : V -> nat * (V * V)),
    F.Subset C b (A.accPaths C M a) /\ (forall q, q ∈ b -> A.InTup C M kx isx x (g q)) /\
    forall x', T.InTupleSpace C M w kx isx x' -> (forall q, q ∈ b -> A.InTup C M kx isx x' (g q)) ->
      A.InTup C M (kx+ky) (catT kx isx isy) (catT kx x' (lfpP w kx ky isy theta x')) (g0 j)).
  { intros j hj; pose proof (hg0 j hj) as hjt; apply inTup_catT in hjt as [[hlt hxt]|[hle [hym [hyi hyz]]]].
    - exists (P.unit C M), (fun _ => g0 j); split.
      + intros q hq; apply (P.mem_sing H) in hq; subst q; apply (A.pt_mem_accPaths C M H).
      + split; [intros; exact hxt|]; intros x' hx' h'; apply inTup_catT; left; split; [exact hlt|exact (h' Pt (proj2 (P.mem_sing H _ _) eq_refl))].
    - pose proof (T.mem_app_sepTuple_imp C M H w ky isy (fun y => theta (catT kx x y)) pred _ _ _ hyi hyz) as [_ hp].
      destruct hp as [b [g [hb [hg ht]]]]; exists b,g; split; [exact hb|split; [exact hg|]].
      intros x' hx' h'; apply inTup_catT; right; split; [exact hle|split; [exact hym|split; [exact hyi|exact (ht x' hx' h')]]]. }
  destruct (R.skolem_supp C M SupportMeta b0 _ hsupport) as [bf [gf hsk]].
  exists (P.sigmaPairs C b0 bf), (fun p => gf (P.sfst C M p) (P.ssnd C M p)); split.
  - intros p hp; apply (P.mem_sigmaPairs H) in hp as [j [q [hj [hq ->]]]].
    apply (A.kpair_mem_accPaths C M H); [exact (hb0 j hj)|exact (proj1 (hsk j hj) q hq)].
  - split.
    + intros p hp; apply (P.mem_sigmaPairs H) in hp as [j [q [hj [hq ->]]]].
      rewrite (P.sfst_kpair M H), (P.ssnd_kpair M H); exact (proj1 (proj2 (hsk j hj)) q hq).
    + intros x' hx' h'; apply (T.lfpTuple_closed C M H w ky isy (fun y => theta (catT kx x' y))
        (hcl x' hx') (hmono x' hx') (fun y hy => hmaps x' y hx' hy) m hm i hi z).
      apply (hs0 _ (catT_mem w kx ky isx isy x' _ hx' (T.lfpTuple_mem C M H w ky isy _))).
      intros j hj; apply (proj2 (proj2 (hsk j hj)) x' hx'); intros q hq.
      assert (hp : P.kpair C j q ∈ P.sigmaPairs C b0 bf) by (apply (P.mem_sigmaPairs H); exists j,q; auto).
      pose proof (h' _ hp) as ht; rewrite (P.sfst_kpair M H), (P.ssnd_kpair M H) in ht; exact ht.
Qed.
End Derived.
End NestedAccessibility.
Print Assumptions NestedAccessibility.lfpP_acc.
