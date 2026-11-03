(** Recursion from induction, source SetModel/GraphRec.lean.
    The recursor graph is an actual set-valued least fixed point. *)
From ConLeche Require Import Primitive SetTheory CoreBridge Family.
Unset Implicit Arguments.
Module GraphRecursion.
Module F := Families.
Section Derived.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Local Notation "x ∈ y" := (P.mem C x y) (at level 50).
Local Notation "'ap'" := (P.app C M).
Definition recSel g i := if P.decide M (exists v, v ∈ ap g i)
  then P.select M (fun v => v ∈ ap g i) else P.pt C M.
Lemma recSel_mem : forall g i, (exists v, v ∈ ap g i) -> recSel g i ∈ ap g i.
Proof. intros g i he; unfold recSel; destruct (P.decide M (exists v, v ∈ ap g i)); [apply P.select_spec; exact he|contradiction]. Qed.
Lemma piSet_mono : forall a b d, (forall x, x ∈ a -> F.Subset C (b x) (d x)) ->
  F.Subset C (P.piSet C M a b) (P.piSet C M a d).
Proof.
  intros a b d hbd f hf; apply (P.mem_piSet M H) in hf as [hs ht]; apply (P.mem_piSet M H); split; [|exact ht].
  intros p hp; apply hs in hp; apply (P.mem_sigmaPairs H) in hp as [x [y [hx [hy he]]]].
  apply (P.mem_sigmaPairs H); exists x,y; repeat split; auto; exact (hbd x hx y hy).
Qed.
Lemma piSet_ext : forall a b f g, f ∈ P.piSet C M a b -> g ∈ P.piSet C M a b ->
  (forall x, x ∈ a -> ap f x = ap g x) -> f = g.
Proof.
  intros a b f g hf hg he; rewrite <- (P.graph_app_eq M H a b f hf), <- (P.graph_app_eq M H a b g hg).
  apply (P.graph_congr H); exact he.
Qed.
Section Graph.
Context {R : Type}.
Variable (level : nat) (u : V) (dec : V -> R -> Prop) (pred : R -> V) (bound : V -> V) (step : R -> V -> V).
Definition gFibre s x := P.sep C M (bound x)
  (fun v => exists d, dec x d /\ exists g, g ∈ P.piSet C M (pred d) (fun j => ap s j) /\ v = step d g).
Definition gStep := P.graph C (fun s => F.famOf C M (fun x => gFibre s x) u) (F.famSpaceIn C M (P.tg C M level) u).
Definition gGraph := F.lfpFamIn C M (P.tg C M level) u gStep.
Lemma app_gStep : forall s, s ∈ F.famSpaceIn C M (P.tg C M level) u ->
  ap gStep s = F.famOf C M (fun x => gFibre s x) u.
Proof. intros s hs; exact (P.app_graph M H (fun t => F.famOf C M (fun x => gFibre t x) u) (F.famSpaceIn C M (P.tg C M level) u) s hs). Qed.
Lemma app_app_gStep : forall s x, s ∈ F.famSpaceIn C M (P.tg C M level) u -> x ∈ u ->
  ap (ap gStep s) x = gFibre s x.
Proof. intros s x hs hx; rewrite (app_gStep s hs); apply (F.app_famOf C M H); exact hx. Qed.
Lemma mem_gFibre : forall s x v, v ∈ gFibre s x <->
  v ∈ bound x /\ exists d, dec x d /\ exists g, g ∈ P.piSet C M (pred d) (fun j => ap s j) /\ v = step d g.
Proof. intros; apply (P.mem_sep M H). Qed.
Lemma gStep_maps : (forall x, x ∈ u -> bound x ∈ @typeU V (fromCore C M H) level) ->
  F.MapsFamIn C M (P.tg C M level) u gStep.
Proof.
  intros hb s hs; rewrite (app_gStep s hs); apply (F.famOf_mem C M H); intros x hx.
  apply (F.subsetClosed_tg C M H level (bound x)).
  - exact (@mem_univ_of_mem_typeU V (fromCore C M H) level (bound x) (hb x hx)).
  - apply (F.sep_subset C M H).
Qed.
Lemma gStep_mono : (forall x, x ∈ u -> forall d, dec x d -> F.Subset C (pred d) u) ->
  F.MonoFamIn C M (P.tg C M level) u gStep.
Proof.
  intros hp s t hs ht hle x hx v hv; rewrite (app_app_gStep s x hs hx) in hv.
  rewrite (app_app_gStep t x ht hx); apply mem_gFibre in hv as [hv [d [hd [g [hg he]]]]].
  apply mem_gFibre; split; [exact hv|exists d; split; [exact hd|exists g; split; [|exact he]]].
  eapply piSet_mono; [|exact hg]. intros j hj; apply hle; exact (hp x hx d hd j hj).
Qed.
Lemma gStep_closed : (forall x, x ∈ u -> bound x ∈ @typeU V (fromCore C M H) level) ->
  F.IsClosedFamIn C M (P.tg C M level) u gStep (F.famOf C M bound u).
Proof.
  intro hb; assert (ht : F.famOf C M bound u ∈ F.famSpaceIn C M (P.tg C M level) u).
  { apply (F.famOf_mem C M H); intros x hx; exact (@mem_univ_of_mem_typeU V (fromCore C M H) level (bound x) (hb x hx)). }
  split; [exact ht|]. intros x hx v hv; rewrite (app_app_gStep _ x ht hx) in hv.
  rewrite (F.app_famOf C M H _ _ x hx); apply mem_gFibre in hv; tauto.
Qed.
Lemma app_gGraph_eq : (forall x, x ∈ u -> bound x ∈ @typeU V (fromCore C M H) level) ->
  (forall x, x ∈ u -> forall d, dec x d -> F.Subset C (pred d) u) -> forall x, x ∈ u ->
  ap gGraph x = gFibre gGraph x.
Proof.
  intros hb hp x hx; unfold gGraph.
  rewrite <- (F.app_lfpFamIn_eq C M H (P.tg C M level) u gStep
    (F.subsetClosed_dropClosed C M _ (F.subsetClosed_tg C M H level)) (F.empty_mem_tg C M H level)
    (ex_intro _ _ (gStep_closed hb)) (gStep_mono hp) (gStep_maps hb) x hx) at 1.
  apply app_app_gStep; [apply (F.lfpFamIn_mem C M H); apply (F.empty_mem_tg C M H)|exact hx].
Qed.
Lemma gGraph_mem_B : (forall x, x ∈ u -> bound x ∈ @typeU V (fromCore C M H) level) ->
  (forall x, x ∈ u -> forall d, dec x d -> F.Subset C (pred d) u) -> forall x v,
  x ∈ u -> v ∈ ap gGraph x -> v ∈ bound x.
Proof. intros hb hp x v hx hv; rewrite (app_gGraph_eq hb hp x hx) in hv; apply mem_gFibre in hv; tauto. Qed.
End Graph.
Definition Single g x := (exists v, v ∈ ap g x) /\ forall v v', v ∈ ap g x -> v' ∈ ap g x -> v = v'.
Lemma huniq_of_dec : forall {R : Type} u (dec : V -> R -> Prop) (bound : V -> V),
  (forall x, x ∈ u -> forall d d', dec x d -> dec x d' -> d = d') ->
  forall x, x ∈ u -> forall d d', dec x d -> dec x d' ->
    d = d' \/ forall v v', v ∈ bound x -> v' ∈ bound x -> v = v'.
Proof. intros R u dec bound he x hx d d' hd hd'; left; eauto. Qed.
Lemma huniq_of_prop : forall {R : Type} u (dec : V -> R -> Prop) (bound : V -> V),
  (forall x, x ∈ u -> bound x ∈ @typeU V (fromCore C M H) 0) ->
  forall x, x ∈ u -> forall d d', dec x d -> dec x d' ->
    d = d' \/ forall v v', v ∈ bound x -> v' ∈ bound x -> v = v'.
Proof.
  intros R u dec bound hb x hx d d' hd hd'; right; intros v v' hv hv'.
  pose proof (hb x hx) as hbx; change (bound x ∈ P.prop C M) in hbx.
  pose proof (proj1 (P.mem_prop M H (bound x)) hbx) as he; rewrite (he v hv), (he v' hv'); reflexivity.
Qed.
Record GraphRecKit (level : nat) (u : V) (R : Type) := {
  Dec : V -> R -> Prop;
  Pred : R -> V;
  Bound : V -> V;
  Step : R -> V -> V;
  hpred : forall x, x ∈ u -> forall d, Dec x d -> F.Subset C (Pred d) u;
  hbound : forall x, x ∈ u -> Bound x ∈ @typeU V (fromCore C M H) level;
  hstep : forall x, x ∈ u -> forall d, Dec x d -> forall g,
    g ∈ P.piSet C M (Pred d) (fun j => ap (gGraph level u Dec Pred Bound Step) j) -> Step d g ∈ Bound x;
  hunique : forall x, x ∈ u -> forall d d', Dec x d -> Dec x d' ->
    d = d' \/ forall v v', v ∈ Bound x -> v' ∈ Bound x -> v = v';
  induction : forall p : V -> Prop,
    (forall x, x ∈ u -> (exists d, Dec x d /\ forall j, j ∈ Pred d -> p j) -> p x) -> forall x, x ∈ u -> p x
}.
Arguments Dec {level u R} _ _ _.
Arguments Pred {level u R} _ _.
Arguments Bound {level u R} _ _.
Arguments Step {level u R} _ _ _.
Arguments hpred {level u R} _ _ _ _ _ _ _.
Arguments hbound {level u R} _ _ _.
Arguments hstep {level u R} _ _ _ _ _ _ _.
Arguments hunique {level u R} _ _ _ _ _ _ _.
Arguments induction {level u R} _ _ _ _ _.
Section Kit.
Context {level : nat} {u : V} {R : Type} (K : GraphRecKit level u R).
Definition G := gGraph level u (Dec K) (Pred K) (Bound K) (Step K).
Definition recAt x := recSel G x.
Lemma app_G_eq : forall x, x ∈ u -> ap G x = gFibre (Dec K) (Pred K) (Bound K) (Step K) G x.
Proof. apply (app_gGraph_eq level u (Dec K) (Pred K) (Bound K) (Step K) (hbound K) (hpred K)). Qed.
Lemma graph_mem_B : forall x v, x ∈ u -> v ∈ ap G x -> v ∈ Bound K x.
Proof. apply (gGraph_mem_B level u (Dec K) (Pred K) (Bound K) (Step K) (hbound K) (hpred K)). Qed.
Lemma exu : forall x, x ∈ u -> Single G x.
Proof.
  apply (induction K (fun x => Single G x)); intros x hx [d [hd hi]].
  assert (hg : P.graph C (fun j => recSel G j) (Pred K d) ∈ P.piSet C M (Pred K d) (fun j => ap G j)).
  { apply (P.graph_mem_piSet M H); intros j hj; apply recSel_mem; exact (proj1 (hi j hj)). }
  split.
  - exists (Step K d (P.graph C (fun j => recSel G j) (Pred K d))).
    rewrite (app_G_eq x hx); apply mem_gFibre; split; [exact (hstep K x hx d hd _ hg)|].
    exists d; split; [exact hd|exists (P.graph C (fun j => recSel G j) (Pred K d)); auto].
  - intros v v' hv hv'; rewrite (app_G_eq x hx) in hv,hv'.
    apply mem_gFibre in hv as [hb [d1 [hd1 [g1 [hg1 he1]]]]].
    apply mem_gFibre in hv' as [hb' [d2 [hd2 [g2 [hg2 he2]]]]].
    destruct (hunique K x hx d d1 hd hd1) as [he|hsub]; [subst d1|exact (hsub _ _ hb hb')].
    destruct (hunique K x hx d d2 hd hd2) as [he|hsub]; [subst d2|exact (hsub _ _ hb hb')].
    rewrite he1,he2; f_equal; eapply piSet_ext; [exact hg1|exact hg2|].
    intros j hj; apply (proj2 (hi j hj)); eapply (P.app_mem_piSet M H); eauto.
Qed.
Lemma rec_mem_G : forall x, x ∈ u -> recAt x ∈ ap G x.
Proof. intros x hx; apply recSel_mem; exact (proj1 (exu x hx)). Qed.
Lemma rec_mem_B : forall x, x ∈ u -> recAt x ∈ Bound K x.
Proof. intros x hx; eapply graph_mem_B; [exact hx|apply rec_mem_G; exact hx]. Qed.
Lemma recGraph_mem_piSet : forall x d, x ∈ u -> Dec K x d ->
  P.graph C recAt (Pred K d) ∈ P.piSet C M (Pred K d) (fun j => ap G j).
Proof. intros x d hx hd; apply (P.graph_mem_piSet M H); intros j hj; apply rec_mem_G; exact (hpred K x hx d hd j hj). Qed.
Lemma rec_eq : forall x d, x ∈ u -> Dec K x d -> recAt x = Step K d (P.graph C recAt (Pred K d)).
Proof.
  intros x d hx hd; pose proof (rec_mem_G x hx) as hv; rewrite (app_G_eq x hx) in hv.
  apply mem_gFibre in hv as [hb [d1 [hd1 [g1 [hg1 he1]]]]].
  destruct (hunique K x hx d d1 hd hd1) as [he|hsub].
  - subst d1; rewrite he1; f_equal; eapply piSet_ext; [exact hg1|exact (recGraph_mem_piSet x d hx hd)|].
    intros j hj; rewrite (P.app_graph M H recAt (Pred K d) j hj).
    apply (proj2 (exu j (hpred K x hx d hd j hj))).
    + eapply (P.app_mem_piSet M H); eauto.
    + apply rec_mem_G; exact (hpred K x hx d hd j hj).
  - apply hsub; [exact hb|apply (hstep K x hx d hd); exact (recGraph_mem_piSet x d hx hd)].
Qed.
End Kit.
End Derived.
End GraphRecursion.
Print Assumptions GraphRecursion.exu.
Print Assumptions GraphRecursion.rec_eq.
