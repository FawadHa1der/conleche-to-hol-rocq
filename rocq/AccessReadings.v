(** Accessibility under dependent products and composition.
    Source: SetModel/Access.lean (Readings section).
    SupportMeta is explicit classical meta-level choice on support functions;
    it does not extend the primitive set-theory core or Meta V. *)
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Sigma Access.
Unset Implicit Arguments.
Module AccessibleReadings.
Module A := Accessibility.
Module F := Families.
Module T := Tuples.
Section Derived.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Local Notation "x ∈ y" := (P.mem C x y) (at level 50).
Local Notation E := (P.empty C M).
Local Notation "'ap'" := (P.app C M).
Context (SupportMeta : P.Meta (V -> nat * (V * V))).
Lemma skolem_supp : forall s (q : V -> V -> (V -> nat * (V * V)) -> Prop),
  (forall x, x ∈ s -> exists b g, q x b g) ->
  exists (bf : V -> V) (gf : V -> V -> nat * (V * V)), forall x, x ∈ s -> q x (bf x) (gf x).
Proof.
  intros s q hq; set (bf := fun x => if P.decide M (x ∈ s) then P.select M (fun b => exists g, q x b g) else E).
  set (gf := fun x => if P.decide M (x ∈ s) then P.select SupportMeta (q x (bf x)) else fun _ => (0,(E,E))).
  exists bf,gf; intros x hx; unfold gf; destruct (P.decide M (x ∈ s)) as [hx'|hn]; [|contradiction].
  apply (P.select_spec SupportMeta); unfold bf; destruct (P.decide M (x ∈ s)) as [hx''|hn]; [|contradiction].
  apply (P.select_spec M); exact (hq x hx).
Qed.
Lemma accRead_pi : forall w k is d a (g : V -> (nat -> V) -> V),
  (forall j, j ∈ d -> A.AccRead C M w k is (g j) a) ->
  A.AccRead C M w k is (fun x => P.piSet C M d (fun j => g j x)) (P.sigmaPairs C d (fun _ => a)).
Proof.
  intros w k is d a g hg x hx f hf.
  destruct (skolem_supp d (fun j b s => F.Subset C b a /\
    (forall q, q ∈ b -> A.InTup C M k is x (s q)) /\
    forall x', T.InTupleSpace C M w k is x' -> (forall q, q ∈ b -> A.InTup C M k is x' (s q)) -> ap f j ∈ g j x')
    (fun j hj => hg j hj x hx (ap f j) (P.app_mem_piSet M H d (fun j => g j x) f j hf hj))) as [bf [gf hsk]].
  exists (P.sigmaPairs C d bf), (fun p => gf (P.sfst C M p) (P.ssnd C M p)); split.
  - intros p hp; apply (P.mem_sigmaPairs H) in hp as [j [q [hj [hq ->]]]].
    apply (P.mem_sigmaPairs H); exists j,q; split; [exact hj|split; [exact (proj1 (hsk j hj) q hq)|reflexivity]].
  - split.
    + intros p hp; apply (P.mem_sigmaPairs H) in hp as [j [q [hj [hq ->]]]].
      rewrite (P.sfst_kpair M H), (P.ssnd_kpair M H); exact (proj1 (proj2 (hsk j hj)) q hq).
    + intros x' hx' hs; rewrite <- (P.graph_app_eq M H d (fun j => g j x) f hf); apply (P.graph_mem_piSet M H).
      intros j hj; apply (proj2 (proj2 (hsk j hj)) x' hx'); intros q hq.
      assert (hp : P.kpair C j q ∈ P.sigmaPairs C d bf) by (apply (P.mem_sigmaPairs H); exists j,q; auto).
      pose proof (hs _ hp) as ht; rewrite (P.sfst_kpair M H), (P.ssnd_kpair M H) in ht; exact ht.
Qed.
Lemma accRead_comp : forall w ki isi ko iso psi a1 a2 g,
  A.AccTuple C M w ki isi ko iso psi a1 ->
  (forall x, T.InTupleSpace C M w ki isi x -> T.InTupleSpace C M w ko iso (psi x)) ->
  A.AccRead C M w ko iso g a2 ->
  A.AccRead C M w ki isi (fun x => g (psi x)) (P.sigmaPairs C a2 (fun _ => a1)).
Proof.
  intros w ki isi ko iso psi a1 a2 g hp hm hg x hx z hz.
  destruct (hg (psi x) (hm x hx) z hz) as [b2 [g2 [hb2 [hg2 hs2]]]].
  destruct (skolem_supp b2 (fun j b s => F.Subset C b a1 /\
    (forall q, q ∈ b -> A.InTup C M ki isi x (s q)) /\
    forall x', T.InTupleSpace C M w ki isi x' -> (forall q, q ∈ b -> A.InTup C M ki isi x' (s q)) ->
      snd (snd (g2 j)) ∈ ap (psi x' (fst (g2 j))) (fst (snd (g2 j))))
    (fun j hj => hp x hx _ (proj1 (hg2 j hj)) _ (proj1 (proj2 (hg2 j hj))) _ (proj2 (proj2 (hg2 j hj))))) as [bf [gf hsk]].
  exists (P.sigmaPairs C b2 bf), (fun p => gf (P.sfst C M p) (P.ssnd C M p)); split.
  - intros p h; apply (P.mem_sigmaPairs H) in h as [j [q [hj [hq ->]]]].
    apply (P.mem_sigmaPairs H); exists j,q; split; [exact (hb2 j hj)|split; [exact (proj1 (hsk j hj) q hq)|reflexivity]].
  - split.
    + intros p h; apply (P.mem_sigmaPairs H) in h as [j [q [hj [hq ->]]]].
      rewrite (P.sfst_kpair M H), (P.ssnd_kpair M H); exact (proj1 (proj2 (hsk j hj)) q hq).
    + intros x' hx' hs; apply (hs2 (psi x') (hm x' hx')); intros j hj; split; [exact (proj1 (hg2 j hj))|].
      split; [exact (proj1 (proj2 (hg2 j hj)))|].
      apply (proj2 (proj2 (hsk j hj)) x' hx'); intros q hq.
      assert (hpq : P.kpair C j q ∈ P.sigmaPairs C b2 bf) by (apply (P.mem_sigmaPairs H); exists j,q; auto).
      pose proof (hs _ hpq) as ht; rewrite (P.sfst_kpair M H), (P.ssnd_kpair M H) in ht; exact ht.
Qed.
Definition taggedAt (a b t : V) := if P.decide M (t = E) then a else b.
Lemma taggedAt_empty : forall a b, taggedAt a b E = a.
Proof. intros; unfold taggedAt; destruct (P.decide M (E = E)); congruence. Qed.
Lemma taggedAt_pt : forall a b, taggedAt a b (P.pt C M) = b.
Proof. intros; unfold taggedAt; destruct (P.decide M (P.pt C M = E)) as [he|hn]; [exfalso; exact (P.pt_ne_empty M H he)|reflexivity]. Qed.
Lemma accRead_prod : forall w k is a1 a2 g h,
  A.AccRead C M w k is g a1 -> A.AccRead C M w k is h a2 ->
  A.AccRead C M w k is (fun x => P.sigmaPairs C (g x) (fun _ => h x))
    (P.sigmaPairs C (P.pair C E (P.pt C M)) (taggedAt a1 a2)).
Proof.
  intros w k is a1 a2 g h hg hh x hx z hz; apply (P.mem_sigmaPairs H) in hz as [y [v [hy [hv ->]]]].
  destruct (hg x hx y hy) as [b1 [g1 [hb1 [hg1 hs1]]]].
  destruct (hh x hx v hv) as [b2 [g2 [hb2 [hg2 hs2]]]].
  exists (P.sigmaPairs C (P.pair C E (P.pt C M)) (taggedAt b1 b2)),
    (fun p => if P.decide M (P.sfst C M p = E) then g1 (P.ssnd C M p) else g2 (P.ssnd C M p)); split.
  - intros p hp; apply (P.mem_sigmaPairs H) in hp as [t [q [ht [hq ->]]]].
    apply (P.mem_sigmaPairs H); exists t,q; split; [exact ht|split; [|reflexivity]].
    unfold taggedAt in *; destruct (P.decide M (t = E)); [apply hb1|apply hb2]; exact hq.
  - split.
    + intros p hp; apply (P.mem_sigmaPairs H) in hp as [t [q [ht [hq ->]]]].
      rewrite (P.sfst_kpair M H), (P.ssnd_kpair M H); unfold taggedAt in hq.
      destruct (P.decide M (t = E)); [apply hg1|apply hg2]; exact hq.
    + intros x' hx' hs; apply (P.mem_sigmaPairs H); exists y,v; split.
      * apply (hs1 x' hx'); intros q hq.
        assert (hp : P.kpair C E q ∈ P.sigmaPairs C (P.pair C E (P.pt C M)) (taggedAt b1 b2)).
        { apply (P.mem_sigmaPairs H); exists E,q; split; [apply (P.pair_spec H); auto|split; [rewrite taggedAt_empty; exact hq|reflexivity]]. }
        pose proof (hs _ hp) as hq'; rewrite (P.sfst_kpair M H), (P.ssnd_kpair M H) in hq'.
        destruct (P.decide M (E = E)); [exact hq'|contradiction].
      * split; [|reflexivity]; apply (hs2 x' hx'); intros q hq.
        assert (hp : P.kpair C (P.pt C M) q ∈ P.sigmaPairs C (P.pair C E (P.pt C M)) (taggedAt b1 b2)).
        { apply (P.mem_sigmaPairs H); exists (P.pt C M),q; split; [apply (P.pair_spec H); auto|split; [rewrite taggedAt_pt; exact hq|reflexivity]]. }
        pose proof (hs _ hp) as hq'; rewrite (P.sfst_kpair M H), (P.ssnd_kpair M H) in hq'.
        destruct (P.decide M (P.pt C M = E)) as [he|hn]; [exfalso; exact (P.pt_ne_empty M H he)|exact hq'].
Qed.
End Derived.
End AccessibleReadings.
Print Assumptions AccessibleReadings.accRead_pi.
Print Assumptions AccessibleReadings.accRead_comp.
