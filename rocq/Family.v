(** Set-valued least pre-fixed families, following the pinned upstream
    SetTheory/Derive/LfpFam.lean. All constructions use the primitive core.
    In particular, fibres that leave their space are dropped to empty. *)
From Stdlib Require Import Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge.
Unset Implicit Arguments.

Module Families.
Section Derived.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Local Notation "x ∈ y" := (P.mem C x y) (at level 50).
Local Notation E := (P.empty C M).
Local Notation Pt := (P.pt C M).
Local Notation "'ap'" := (P.app C M).

Definition Subset (a b : V) := forall x, x ∈ a -> x ∈ b.
Lemma subset_refl : forall a, Subset a a.
Proof. unfold Subset; auto. Qed.
Lemma subset_trans : forall a b d, Subset a b -> Subset b d -> Subset a d.
Proof. unfold Subset; eauto. Qed.
Lemma subset_antisymm : forall a b, Subset a b -> Subset b a -> a = b.
Proof. intros a b ha hb; apply (P.ext H); intro x; split; auto. Qed.
Lemma empty_subset : forall a, Subset E a.
Proof. intros a x hx; exfalso; exact (P.not_mem_empty M H x hx). Qed.
Lemma sep_subset : forall a pred, Subset (P.sep C M a pred) a.
Proof. intros a pred x hx; apply (P.mem_sep M H) in hx; tauto. Qed.
Definition Strict a := a <> Pt /\ ~ Pt ∈ a.
Definition strictU n := match n with
  | 0 => P.prop C M
  | S _ => P.sep C M (P.tg C M n) Strict
  end.
Lemma mem_strictU_pos : forall n a, n <> 0 ->
  (a ∈ strictU n <-> a ∈ P.tg C M n /\ Strict a).
Proof. intros [|n] a hn; [contradiction|apply (P.mem_sep M H)]. Qed.
Lemma strict_empty : Strict E.
Proof. split; [intro he; apply (P.pt_ne_empty M H); symmetry; exact he|apply (P.not_mem_empty M H)]. Qed.
Lemma empty_mem_tg : forall n, E ∈ P.tg C M n.
Proof.
  induction n; [apply (P.mem_prop M H); intros x hx; exfalso; exact (P.not_mem_empty M H x hx)|].
  eapply (P.tg_subset_succ M H); exact IHn.
Qed.
Lemma empty_mem_strictU : forall n, E ∈ strictU n.
Proof.
  intros [|n]; [apply empty_mem_tg with (n:=0)|].
  apply (P.mem_sep M H); split; [apply empty_mem_tg|apply strict_empty].
Qed.
Lemma strictU_subset_typeU : forall n, Subset (strictU n) (@typeU V (fromCore C M H) n).
Proof.
  intros [|n] a ha; [exact ha|].
  apply (P.mem_sep M H) in ha as [hat hs].
  apply (P.mem_sep M H); split; [exact hat|right; exact hs].
Qed.
Definition SubsetClosed k := forall a b, a ∈ k -> Subset b a -> b ∈ k.
Definition DropClosed k := forall z s y,
  z ∈ k -> Subset s z -> ~ s ∈ k -> y ∈ k -> Subset y s -> y = E.
Lemma subsetClosed_dropClosed : forall k, SubsetClosed k -> DropClosed k.
Proof. unfold SubsetClosed, DropClosed; intros; exfalso; eauto. Qed.
Lemma subsetClosed_tg : forall n, SubsetClosed (P.tg C M n).
Proof.
  intros [|n] a b ha hba.
  - apply (P.mem_prop M H); intros x hx; exact (proj1 (P.mem_prop M H a) ha x (hba x hx)).
  - eapply P.tg_subset_mem; [apply (P.chain_tg H)|exact ha|exact hba].
Qed.
Lemma eq_pt_of_subset_pt : forall a x, Subset a Pt -> x ∈ a -> a = Pt.
Proof.
  intros a x ha hx; apply subset_antisymm; [exact ha|].
  intros z hz; pose proof (P.pt_subsingleton M H x z (ha x hx) hz) as he; now rewrite <- he.
Qed.
Lemma strictU_dropClosed : forall n, DropClosed (strictU n).
Proof.
  intros [|n].
  - apply subsetClosed_dropClosed; apply (subsetClosed_tg 0).
  - intros z s y hz hsz hns hy hys.
    apply (P.mem_sep M H) in hz as [hzt [hzne hzpt]].
    apply (P.mem_sep M H) in hy as [hyt [hyne hypt]].
    assert (hspt : s = Pt).
    { destruct (P.decide M (s = Pt)) as [he|hne]; [exact he|].
      exfalso; apply hns; apply (P.mem_sep M H); split.
      - exact (subsetClosed_tg (S n) z s hzt hsz).
      - split; [exact hne|intro hp; apply hzpt; exact (hsz Pt hp)]. }
    subst s; apply subset_antisymm; [|apply empty_subset].
    intros x hx; exfalso; apply hyne; exact (eq_pt_of_subset_pt y x hys hx).
Qed.
Definition dropTo k s := if P.decide M (s ∈ k) then s else E.
Lemma dropTo_of_mem : forall k s, s ∈ k -> dropTo k s = s.
Proof. intros k s hs; unfold dropTo; destruct (P.decide M (s ∈ k)); congruence. Qed.
Lemma dropTo_mem : forall k, E ∈ k -> forall s, dropTo k s ∈ k.
Proof. intros k he s; unfold dropTo; destruct (P.decide M (s ∈ k)); assumption. Qed.
Lemma dropTo_subset : forall k s, Subset (dropTo k s) s.
Proof. intros k s; unfold dropTo; destruct (P.decide M (s ∈ k)); [apply subset_refl|apply empty_subset]. Qed.
Lemma subset_dropTo : forall k z s y,
  DropClosed k -> z ∈ k -> Subset s z -> y ∈ k -> Subset y s -> Subset y (dropTo k s).
Proof.
  intros k z s y hd hz hsz hy hys; unfold dropTo; destruct (P.decide M (s ∈ k)) as [hs|hns].
  - exact hys.
  - rewrite (hd z s y hz hsz hns hy hys); apply subset_refl.
Qed.
Definition FamLe i x y := forall j, j ∈ i -> Subset (ap x j) (ap y j).
Lemma FamLe_refl : forall i x, FamLe i x x.
Proof. unfold FamLe; intros; apply subset_refl. Qed.
Lemma FamLe_trans : forall i x y z, FamLe i x y -> FamLe i y z -> FamLe i x z.
Proof. unfold FamLe; intros; eapply subset_trans; eauto. Qed.
Definition famSpaceIn k i := if P.decide M (exists j, j ∈ i)
  then P.piSet C M i (fun _ => k) else P.unit C M.
Definition famOf (g : V -> V) i := if P.decide M (exists j, j ∈ i)
  then P.graph C g i else Pt.
Lemma famSpaceIn_of_ne : forall k i, (exists j, j ∈ i) -> famSpaceIn k i = P.piSet C M i (fun _ => k).
Proof. intros; unfold famSpaceIn; destruct (P.decide M (exists j, j ∈ i)); tauto. Qed.
Lemma famSpaceIn_of_empty : forall k i, (~ exists j, j ∈ i) -> famSpaceIn k i = P.unit C M.
Proof. intros; unfold famSpaceIn; destruct (P.decide M (exists j, j ∈ i)); tauto. Qed.
Lemma famOf_of_ne : forall g i, (exists j, j ∈ i) -> famOf g i = P.graph C g i.
Proof. intros; unfold famOf; destruct (P.decide M (exists j, j ∈ i)); tauto. Qed.
Lemma famOf_of_empty : forall g i, (~ exists j, j ∈ i) -> famOf g i = Pt.
Proof. intros; unfold famOf; destruct (P.decide M (exists j, j ∈ i)); tauto. Qed.
Lemma app_famOf : forall g i j, j ∈ i -> ap (famOf g i) j = g j.
Proof.
  intros g i j hj; rewrite (famOf_of_ne g i); [apply (P.app_graph M H); exact hj|exists j; exact hj].
Qed.
Lemma famOf_congr : forall g g' i, (forall j, j ∈ i -> g j = g' j) -> famOf g i = famOf g' i.
Proof.
  intros g g' i he; unfold famOf; destruct (P.decide M (exists j, j ∈ i)); [apply (P.graph_congr H); exact he|reflexivity].
Qed.
Lemma famSpaceIn_app : forall k i x j, x ∈ famSpaceIn k i -> j ∈ i -> ap x j ∈ k.
Proof.
  intros k i x j hx hj; rewrite (famSpaceIn_of_ne k i) in hx; [|exists j; exact hj].
  exact (P.app_mem_piSet M H i (fun _ => k) x j hx hj).
Qed.
Lemma famOf_app_eq : forall k i x, x ∈ famSpaceIn k i -> famOf (fun j => ap x j) i = x.
Proof.
  intros k i x hx; unfold famSpaceIn in hx; unfold famOf.
  destruct (P.decide M (exists j, j ∈ i)) as [hi|hn].
  - exact (P.graph_app_eq M H i (fun _ => k) x hx).
  - apply (P.mem_sing H) in hx; symmetry; exact hx.
Qed.
Lemma famSpaceIn_ext : forall k i x y, x ∈ famSpaceIn k i -> y ∈ famSpaceIn k i ->
  (forall j, j ∈ i -> ap x j = ap y j) -> x = y.
Proof.
  intros k i x y hx hy he; rewrite <- (famOf_app_eq k i x hx), <- (famOf_app_eq k i y hy).
  apply famOf_congr; exact he.
Qed.
Lemma famOf_mem : forall k i g, (forall j, j ∈ i -> g j ∈ k) -> famOf g i ∈ famSpaceIn k i.
Proof.
  intros k i g hg; unfold famOf, famSpaceIn; destruct (P.decide M (exists j, j ∈ i)).
  - apply (P.graph_mem_piSet M H); exact hg.
  - apply (P.mem_sing H); reflexivity.
Qed.
Lemma famSpaceIn_mono : forall k d i, Subset k d -> Subset (famSpaceIn k i) (famSpaceIn d i).
Proof.
  intros k d i hkd x hx; rewrite <- (famOf_app_eq k i x hx); apply famOf_mem.
  intros j hj; apply hkd; eapply famSpaceIn_app; eauto.
Qed.
Definition IsClosedFamIn k i f x := x ∈ famSpaceIn k i /\ FamLe i (ap f x) x.
Definition MonoFamIn k i f := forall x y, x ∈ famSpaceIn k i -> y ∈ famSpaceIn k i ->
  FamLe i x y -> FamLe i (ap f x) (ap f y).
Definition MapsFamIn k i f := forall x, x ∈ famSpaceIn k i -> ap f x ∈ famSpaceIn k i.
Definition lfpFamIn k i f :=
  if P.decide M (exists l, IsClosedFamIn k i f l) then
    famOf (fun j => dropTo k (P.sep C M (ap (P.select M (IsClosedFamIn k i f)) j)
      (fun x => forall y, IsClosedFamIn k i f y -> x ∈ ap y j))) i
  else famOf (fun _ => E) i.
Lemma forall_of_mem_app_lfpFamIn : forall k i f,
  (exists l, IsClosedFamIn k i f l) -> forall j x, j ∈ i -> x ∈ ap (lfpFamIn k i f) j ->
  forall y, IsClosedFamIn k i f y -> x ∈ ap y j.
Proof.
  intros k i f he j x hj hx; unfold lfpFamIn in hx.
  destruct (P.decide M (exists l, IsClosedFamIn k i f l)); [|contradiction].
  rewrite app_famOf in hx; [|exact hj]. apply dropTo_subset in hx.
  apply (P.mem_sep M H) in hx; tauto.
Qed.
Lemma subset_app_lfpFamIn : forall k i f,
  DropClosed k -> (exists l, IsClosedFamIn k i f l) -> forall j y,
  j ∈ i -> y ∈ k -> (forall x, IsClosedFamIn k i f x -> Subset y (ap x j)) ->
  Subset y (ap (lfpFamIn k i f) j).
Proof.
  intros k i f hd he j y hj hy hsub; unfold lfpFamIn.
  destruct (P.decide M (exists l, IsClosedFamIn k i f l)) as [he'|hn]; [|contradiction].
  rewrite app_famOf; [|exact hj].
  pose proof (P.select_spec M (IsClosedFamIn k i f) he) as hs.
  eapply subset_dropTo; [exact hd|eapply famSpaceIn_app; [exact (proj1 hs)|exact hj]|apply sep_subset|exact hy|].
  intros x hx; apply (P.mem_sep M H); split.
  - exact (hsub _ hs x hx).
  - intros z hz; exact (hsub z hz x hx).
Qed.
Lemma lfpFamIn_le : forall k i f x, IsClosedFamIn k i f x -> FamLe i (lfpFamIn k i f) x.
Proof.
  intros k i f x hx j hj z hz; eapply forall_of_mem_app_lfpFamIn; eauto; exists x; exact hx.
Qed.
Lemma lfpFamIn_mem : forall k i f, E ∈ k -> lfpFamIn k i f ∈ famSpaceIn k i.
Proof.
  intros k i f he; unfold lfpFamIn; destruct (P.decide M (exists l, IsClosedFamIn k i f l));
    apply famOf_mem; intros; [apply dropTo_mem|]; exact he.
Qed.
Lemma lfpFamIn_closed : forall k i f,
  DropClosed k -> E ∈ k -> (exists l, IsClosedFamIn k i f l) -> MonoFamIn k i f -> MapsFamIn k i f ->
  FamLe i (ap f (lfpFamIn k i f)) (lfpFamIn k i f).
Proof.
  intros k i f hd he hex hmono hmaps j hj.
  apply subset_app_lfpFamIn; auto.
  - eapply famSpaceIn_app; [apply hmaps; apply lfpFamIn_mem; exact he|exact hj].
  - intros x hx; eapply subset_trans.
    + apply (hmono _ x (lfpFamIn_mem k i f he) (proj1 hx) (lfpFamIn_le k i f x hx) j hj).
    + exact (proj2 hx j hj).
Qed.
Lemma lfpFamIn_fixed : forall k i f,
  DropClosed k -> E ∈ k -> (exists l, IsClosedFamIn k i f l) -> MonoFamIn k i f -> MapsFamIn k i f ->
  FamLe i (lfpFamIn k i f) (ap f (lfpFamIn k i f)).
Proof.
  intros k i f hd he hex hmono hmaps; apply lfpFamIn_le; split.
  - apply hmaps; apply lfpFamIn_mem; exact he.
  - apply hmono.
    + apply hmaps; apply lfpFamIn_mem; exact he.
    + apply lfpFamIn_mem; exact he.
    + apply lfpFamIn_closed; assumption.
Qed.
Lemma app_lfpFamIn_eq : forall k i f,
  DropClosed k -> E ∈ k -> (exists l, IsClosedFamIn k i f l) -> MonoFamIn k i f -> MapsFamIn k i f ->
  forall j, j ∈ i -> ap (ap f (lfpFamIn k i f)) j = ap (lfpFamIn k i f) j.
Proof.
  intros k i f hd he hex hmono hmaps j hj; apply subset_antisymm.
  - exact (lfpFamIn_closed k i f hd he hex hmono hmaps j hj).
  - exact (lfpFamIn_fixed k i f hd he hex hmono hmaps j hj).
Qed.
Definition famSpace w i := famSpaceIn (strictU w) i.
Definition lfpFamSet w i f := lfpFamIn (strictU w) i f.
Lemma famSpace_app : forall w i x j, x ∈ famSpace w i -> j ∈ i -> ap x j ∈ strictU w.
Proof. intros; eapply famSpaceIn_app; eauto. Qed.
Lemma famSpace_app_typeU : forall w i x j, x ∈ famSpace w i -> j ∈ i ->
  ap x j ∈ @typeU V (fromCore C M H) w.
Proof. intros; apply strictU_subset_typeU; eapply famSpace_app; eauto. Qed.
Lemma famSpace_subset_typeU : forall w i, Subset (famSpace w i) (famSpaceIn (@typeU V (fromCore C M H) w) i).
Proof. intros; apply famSpaceIn_mono; apply strictU_subset_typeU. Qed.
Lemma famOf_mem_famSpace : forall w i g, (forall j, j ∈ i -> g j ∈ strictU w) -> famOf g i ∈ famSpace w i.
Proof. intros; apply famOf_mem; assumption. Qed.
Lemma lfpFamSet_mem : forall w i f, lfpFamSet w i f ∈ famSpace w i.
Proof. intros; apply lfpFamIn_mem; apply empty_mem_strictU. Qed.
Lemma strictU_famUnion_mem : forall w a g, w <> 0 -> a ∈ P.tg C M w ->
  (forall x, x ∈ a -> g x ∈ strictU w) -> P.union C (P.image C g a) ∈ strictU w.
Proof.
  intros [|w] a g hw ha hg; [contradiction|]. apply (P.mem_sep M H); split.
  - eapply (P.tg_union_mem M H); [apply (P.chain_tg H)|].
    eapply (P.tg_image_mem M H); [apply (P.chain_tg H)|exact ha|].
    intros x hx; exact (proj1 (proj1 (P.mem_sep M H _ _ _) (hg x hx))).
  - split.
    + intro heq.
      pose proof (P.pt_inhabited M H) as ht; rewrite <- heq in ht.
      apply (P.union_spec H) in ht as [y [hy hty]].
      apply (P.image_spec H) in hy as [x [hx ->]].
      pose proof (hg x hx) as hgx; apply (P.mem_sep M H) in hgx as [_ [hne _]].
      apply hne; apply eq_pt_of_subset_pt with (x:=P.ptTag C M); [|exact hty].
      intros z hz; rewrite <- heq; apply (P.union_spec H); exists (g x); split; [apply (P.image_spec H); exists x; auto|exact hz].
    + intro hp; apply (P.union_spec H) in hp as [y [hy hpy]].
      apply (P.image_spec H) in hy as [x [hx ->]].
      pose proof (hg x hx) as hgx; apply (P.mem_sep M H) in hgx as [_ [_ hnp]]; exact (hnp hpy).
Qed.
End Derived.
End Families.

Print Assumptions Families.lfpFamIn_mem.
Print Assumptions Families.app_lfpFamIn_eq.
Print Assumptions Families.strictU_dropClosed.
