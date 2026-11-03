(** Accessibility in an abstract parameter, restricted to a component group.
    Source: SetModel/Access.lean (ParamGroup).
    ObjChoice is explicit classical choice of object-valued support functions;
    no primitive set-theory operations or laws are added. *)
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Access.
Unset Implicit Arguments.
Module ParameterGroupAccessibility.
Module A := Accessibility.
Module F := Families.
Module T := Tuples.
Section Derived.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Local Notation "x ∈ y" := (P.mem C x y) (at level 50).
Local Notation E := (P.empty C M).
Local Notation Pt := (P.pt C M).
Local Notation "'ap'" := (P.app C M).
Context {Param Obj : Type} (obj0 : Obj) (ObjChoice : P.Meta (V -> Obj)).
Definition ItemIn ky (group : nat -> Prop) (hasp : Param -> Obj -> Prop) (isy : nat -> V) p y
  (item : Obj + (nat * (V * V))) := match item with
  | inl o => hasp p o
  | inr t => group (fst t) /\ A.InTup C M ky isy y t
  end.
Definition AccJointG w ky (isy : Param -> nat -> V) (sp : Param -> Prop) (rp : Param -> Param -> Prop)
  (hasp : Param -> Obj -> Prop) group (theta : Param -> (nat -> V) -> nat -> V) (bound : Param -> V) :=
  forall p y, sp p -> T.InTupleSpace C M w ky (isy p) y -> forall m, m < ky -> group m ->
  forall i, i ∈ isy p m -> forall x, x ∈ ap (theta p y m) i ->
    exists b (g : V -> Obj + (nat * (V * V))), F.Subset C b (bound p) /\
      (forall j, j ∈ b -> ItemIn ky group hasp (isy p) p y (g j)) /\
      forall p' y', rp p p' -> sp p' -> T.InTupleSpace C M w ky (isy p') y' ->
        (forall j, j ∈ b -> ItemIn ky group hasp (isy p') p' y' (g j)) -> x ∈ ap (theta p' y' m) i.
Lemma skolem_suppG : forall s (q : V -> V -> (V -> Obj) -> Prop),
  (forall x, x ∈ s -> exists b g, q x b g) ->
  exists (bf : V -> V) (gf : V -> V -> Obj), forall x, x ∈ s -> q x (bf x) (gf x).
Proof.
  intros s q hq; set (bf := fun x => if P.decide M (x ∈ s) then P.select M (fun b => exists g, q x b g) else E).
  set (gf := fun x => if P.decide M (x ∈ s) then P.select ObjChoice (q x (bf x)) else fun _ => obj0).
  exists bf,gf; intros x hx; unfold gf; destruct (P.decide M (x ∈ s)); [|contradiction].
  apply (P.select_spec ObjChoice); unfold bf; destruct (P.decide M (x ∈ s)); [|contradiction].
  apply (P.select_spec M); exact (hq x hx).
Qed.
Lemma lfpP_acc_group : forall w ky isy sp rp hasp group theta bound,
  (forall p p', rp p p' -> forall m, group m -> isy p m = isy p' m) ->
  (forall p, sp p -> exists l, T.IsClosedTuple C M w ky (isy p) (theta p) l) ->
  (forall p, sp p -> T.MapsTuple C M w ky (isy p) (theta p)) ->
  (forall p, sp p -> exists a, A.AccTuple C M w ky (isy p) ky (isy p) (theta p) a) ->
  AccJointG w ky isy sp rp hasp group theta bound ->
  forall p, sp p -> forall m, m < ky -> group m -> forall i, i ∈ isy p m -> forall x,
  x ∈ ap (T.lfpTuple C M w ky (isy p) (theta p) m) i ->
    exists b (g : V -> Obj), F.Subset C b (A.accPaths C M (bound p)) /\ (forall j, j ∈ b -> hasp p (g j)) /\
      forall p', rp p p' -> sp p' -> (forall j, j ∈ b -> hasp p' (g j)) ->
        x ∈ ap (T.lfpTuple C M w ky (isy p') (theta p') m) i.
Proof.
  intros w ky isy sp rp hasp group theta bound his hcl hmaps hsacc hacc.
  assert (hmono : forall p, sp p -> T.MonoTuple C M w ky (isy p) (theta p)).
  { intros p hp; destruct (hsacc p hp) as [a ha]; exact (A.AccTuple_mono C M w ky (isy p) (theta p) a ha). }
  intros p hp.
  set (pred := fun m i x => group m -> exists b (g : V -> Obj), F.Subset C b (A.accPaths C M (bound p)) /\
    (forall j, j ∈ b -> hasp p (g j)) /\
    forall p', rp p p' -> sp p' -> (forall j, j ∈ b -> hasp p' (g j)) -> x ∈ ap (T.lfpTuple C M w ky (isy p') (theta p') m) i).
  assert (hind : forall m, m < ky -> forall i, i ∈ isy p m -> forall x,
    x ∈ ap (T.lfpTuple C M w ky (isy p) (theta p) m) i -> pred m i x).
  { apply (T.lfpTuple_induction C M H w ky (isy p) (theta p) (hcl p hp) (hmono p hp) (hmaps p hp) pred).
    intros m hm i hi x hx hg.
    set (s := T.sepTuple C M w ky (isy p) (theta p) pred).
    assert (hs : T.InTupleSpace C M w ky (isy p) s) by (apply (T.sepTuple_mem C M H)).
    destruct (hacc p s hp hs m hm hg i hi x hx) as [b0 [g0 [hb0 [hg0 hs0]]]].
    assert (hsupport : forall j, j ∈ b0 -> exists b (g : V -> Obj),
      F.Subset C b (A.accPaths C M (bound p)) /\ (forall q, q ∈ b -> hasp p (g q)) /\
      forall p', rp p p' -> sp p' -> (forall q, q ∈ b -> hasp p' (g q)) ->
        ItemIn ky group hasp (isy p') p' (T.lfpTuple C M w ky (isy p') (theta p')) (g0 j)).
    { intros j hj; pose proof (hg0 j hj) as ht; destruct (g0 j) as [o|t] eqn:heitem; simpl in ht |- *.
      - exists (P.unit C M),(fun _ => o); split.
        + intros q hq; apply (P.mem_sing H) in hq; subst q; apply (A.pt_mem_accPaths C M H).
        + split; [intros; exact ht|]; intros p' hr hp' h'; exact (h' Pt (proj2 (P.mem_sing H _ _) eq_refl)).
      - destruct ht as [hgroup [htm [hti htx]]].
        destruct (proj2 (T.mem_app_sepTuple_imp C M H w ky (isy p) (theta p) pred _ _ _ hti htx) hgroup)
          as [b [g [hb [hgp hsp]]]]; exists b,g; split; [exact hb|split; [exact hgp|]].
        intros p' hr hp' h'; split; [exact hgroup|split; [exact htm|split]].
        + rewrite <- (his p p' hr (fst t) hgroup); exact hti.
        + exact (hsp p' hr hp' h'). }
    destruct (skolem_suppG b0 _ hsupport) as [bf [gf hsk]].
    exists (P.sigmaPairs C b0 bf),(fun q => gf (P.sfst C M q) (P.ssnd C M q)); split.
    - intros q hq; apply (P.mem_sigmaPairs H) in hq as [j [r [hj [hr ->]]]].
      apply (A.kpair_mem_accPaths C M H); [exact (hb0 j hj)|exact (proj1 (hsk j hj) r hr)].
    - split.
      + intros q hq; apply (P.mem_sigmaPairs H) in hq as [j [r [hj [hr ->]]]].
        rewrite (P.sfst_kpair M H), (P.ssnd_kpair M H); exact (proj1 (proj2 (hsk j hj)) r hr).
      + intros p' hrel hp' h'.
        assert (hi' : i ∈ isy p' m) by (rewrite <- (his p p' hrel m hg); exact hi).
        apply (T.lfpTuple_closed C M H w ky (isy p') (theta p') (hcl p' hp') (hmono p' hp') (hmaps p' hp') m hm i hi' x).
        apply (hs0 p' _ hrel hp' (T.lfpTuple_mem C M H w ky (isy p') (theta p'))).
        intros j hj; apply (proj2 (proj2 (hsk j hj)) p' hrel hp'); intros q hq.
        assert (hq' : P.kpair C j q ∈ P.sigmaPairs C b0 bf) by (apply (P.mem_sigmaPairs H); exists j,q; auto).
        pose proof (h' _ hq') as ht; rewrite (P.sfst_kpair M H), (P.ssnd_kpair M H) in ht; exact ht. }
  intros m hm hg i hi x hx; exact (hind m hm i hi x hx hg).
Qed.
End Derived.
End ParameterGroupAccessibility.
Print Assumptions ParameterGroupAccessibility.lfpP_acc_group.
