(** Dependent sums, units at a level, and global choice. Sources:
    SetTheory/Derive/{Sigma,Choice}.lean at UPSTREAM.lock.json. *)
From Stdlib Require Import Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family.
Unset Implicit Arguments.
Module DependentPairs.
Section Derived.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Local Notation "x ∈ y" := (P.mem C x y) (at level 50).
Local Notation E := (P.empty C M).
Local Notation Pt := (P.pt C M).
Let ST : SetTheory V := fromCore C M H.
Definition truthValue pred := P.sep C M (P.unit C M) (fun _ => pred).
Lemma truthValue_fromCore : forall pred, truthValue pred = @truthVal V ST pred.
Proof. reflexivity. Qed.
Lemma mem_truthValue : forall pred z, z ∈ truthValue pred <-> z = Pt /\ pred.
Proof. intros pred z; unfold truthValue, P.unit; rewrite (P.mem_sep M H), (P.mem_sing H); reflexivity. Qed.
Lemma truthValue_prop : forall pred, truthValue pred ∈ P.prop C M.
Proof. intros pred; apply (P.mem_prop M H); intros z hz; apply mem_truthValue in hz; tauto. Qed.
Definition sigmaSet w a b := match w with
  | 0 => truthValue (exists x, x ∈ a /\ exists y, y ∈ b x)
  | S _ => P.sigmaPairs C a b
  end.
Definition spair := P.kpair C.
Lemma sigmaSet_pos : forall w a b, w <> 0 -> sigmaSet w a b = P.sigmaPairs C a b.
Proof. intros [|w] a b hw; [contradiction|reflexivity]. Qed.
Lemma sigma_congr : forall w a b d, (forall x, x ∈ a -> b x = d x) -> sigmaSet w a b = sigmaSet w a d.
Proof.
  intros [|w] a b d he; simpl.
  - apply (P.ext H); intro z; rewrite !mem_truthValue; split; intros [hz [x [hx [y hy]]]]; split; [exact hz| |exact hz|].
    + exists x; split; [exact hx|exists y; rewrite <- (he x hx); exact hy].
    + exists x; split; [exact hx|exists y; rewrite (he x hx); exact hy].
  - apply (P.sigmaPairs_congr H); exact he.
Qed.
Lemma spair_mem : forall w a b x y, w <> 0 -> x ∈ a -> y ∈ b x -> spair x y ∈ sigmaSet w a b.
Proof. intros; rewrite sigmaSet_pos; [apply (P.mem_sigmaPairs H); exists x,y; auto|assumption]. Qed.
Lemma pt_mem_sigma : forall a b x y, x ∈ a -> y ∈ b x -> Pt ∈ sigmaSet 0 a b.
Proof. intros; apply mem_truthValue; split; [reflexivity|exists x; split; [assumption|exists y; assumption]]. Qed.
Lemma mem_sigma_elim : forall w a b t, t ∈ sigmaSet w a b ->
  exists x y, x ∈ a /\ y ∈ b x /\ (w = 0 -> t = Pt) /\ (w <> 0 -> t = spair x y).
Proof.
  intros [|w] a b t ht.
  - apply mem_truthValue in ht as [he [x [hx [y hy]]]]; exists x,y; repeat split; auto; contradiction.
  - apply (P.mem_sigmaPairs H) in ht as [x [y [hx [hy he]]]]; exists x,y; repeat split; auto; discriminate.
Qed.
Lemma strict_of_kpairs : forall a, (forall z, z ∈ a -> exists x y, z = P.kpair C x y) -> Families.Strict C M a.
Proof.
  intros a hp; split.
  - intro he; subst a; destruct (hp _ (P.pt_inhabited M H)) as [x [y he]]. exact (P.tag_ne_kpair M H x y he).
  - intro hpt; destruct (hp _ hpt) as [x [y he]]. exact (P.pt_ne_kpair M H x y he).
Qed.
Lemma strict_sigmaPairs : forall a b, Families.Strict C M (P.sigmaPairs C a b).
Proof. intros a b; apply strict_of_kpairs; intros z hz; apply (P.mem_sigmaPairs H) in hz as [x [y [_ [_ he]]]]; exists x,y; exact he. Qed.
Lemma sigma_mem_typeU_tg : forall u v a b,
  a ∈ P.tg C M u -> (forall x, x ∈ a -> b x ∈ P.tg C M v) ->
  sigmaSet (Nat.max u v) a b ∈ @typeU V ST (Nat.max u v).
Proof.
  intros u v a b ha hb; destruct (Nat.eq_dec (Nat.max u v) 0) as [he|hne].
  - rewrite he; apply truthValue_prop.
  - rewrite (sigmaSet_pos (Nat.max u v) a b hne).
    apply (proj2 (@mem_typeU_pos V ST (Nat.max u v) (P.sigmaPairs C a b) hne)); split.
    + eapply (P.tg_sigmaPairs_mem M H).
      * exact (@P.tg_positive V C M H (Nat.max u v) hne).
      * exact (@P.tg_mono V C M H (Nat.max u v) u a (Nat.le_max_l u v) ha).
      * intros x hx; exact (@P.tg_mono V C M H (Nat.max u v) v (b x) (Nat.le_max_r u v) (hb x hx)).
    + right; apply strict_sigmaPairs.
Qed.
Lemma sigma_mem_typeU : forall u v a b,
  a ∈ @typeU V ST u -> (forall x, x ∈ a -> b x ∈ @typeU V ST v) ->
  sigmaSet (Nat.max u v) a b ∈ @typeU V ST (Nat.max u v).
Proof.
  intros u v a b ha hb; apply sigma_mem_typeU_tg.
  - exact (@mem_univ_of_mem_typeU V ST u a ha).
  - intros x hx; exact (@mem_univ_of_mem_typeU V ST v (b x) (hb x hx)).
Qed.
Lemma sigma_regime : forall w a b,
  (w = 0 -> sigmaSet w a b ∈ P.prop C M) /\ (w <> 0 -> Families.Strict C M (sigmaSet w a b)).
Proof. intros [|w] a b; split; intros; try discriminate; try contradiction; [apply truthValue_prop|apply strict_sigmaPairs]. Qed.
Lemma sfst_spair : forall x y, P.sfst C M (spair x y) = x.
Proof. intros; apply (P.sfst_kpair M H). Qed.
Lemma ssnd_spair : forall x y, P.ssnd C M (spair x y) = y.
Proof. intros; apply (P.ssnd_kpair M H). Qed.
Lemma sfst_pt : P.sfst C M Pt = Pt.
Proof. unfold P.sfst; destruct (P.decide M (exists a b, Pt = P.kpair C a b)) as [[a [b he]]|hn]; [exfalso; exact (P.pt_ne_kpair M H a b he)|reflexivity]. Qed.
Lemma ssnd_pt : P.ssnd C M Pt = Pt.
Proof. unfold P.ssnd; destruct (P.decide M (exists a b, Pt = P.kpair C a b)) as [[a [b he]]|hn]; [exfalso; exact (P.pt_ne_kpair M H a b he)|reflexivity]. Qed.
Lemma sfst_empty : P.sfst C M E = Pt.
Proof. unfold P.sfst; destruct (P.decide M (exists a b, E = P.kpair C a b)) as [[a [b he]]|hn]; [exfalso; apply (P.kpair_ne_empty M H a b); symmetry; exact he|reflexivity]. Qed.
Lemma ssnd_empty : P.ssnd C M E = Pt.
Proof. unfold P.ssnd; destruct (P.decide M (exists a b, E = P.kpair C a b)) as [[a [b he]]|hn]; [exfalso; apply (P.kpair_ne_empty M H a b); symmetry; exact he|reflexivity]. Qed.
Definition unitSetAt w := match w with 0 => P.unit C M | S _ => P.sing C E end.
Definition unitAt w := match w with 0 => Pt | S _ => E end.
Lemma mem_unitSetAt : forall w z, z ∈ unitSetAt w <-> z = unitAt w.
Proof. intros [|w] z; apply (P.mem_sing H). Qed.
Lemma unitAt_mem_unitSetAt : forall w, unitAt w ∈ unitSetAt w.
Proof. intro w; apply mem_unitSetAt; reflexivity. Qed.
Lemma strict_sing_empty : Families.Strict C M (P.sing C E).
Proof.
  split.
  - intro he; assert (hept : E ∈ Pt) by (rewrite <- he; apply (P.mem_sing H); reflexivity).
    apply (P.mem_pt M H) in hept; pose proof (P.empty_mem_tag M H) as ht.
    rewrite <- hept in ht; exact (P.not_mem_empty M H E ht).
  - intro hp; apply (P.mem_sing H) in hp; exact (P.pt_ne_empty M H hp).
Qed.
Lemma unitSetAt_mem_typeU : forall w, unitSetAt w ∈ @typeU V ST w.
Proof.
  intros [|w].
  - apply (P.mem_prop M H); intros z hz; now apply (P.mem_sing H) in hz.
  - apply (proj2 (@mem_typeU_pos V ST (S w) (unitSetAt (S w)) ltac:(discriminate))); split.
    + eapply (P.tg_sing_mem M H); [apply (P.chain_tg H)|apply (Families.empty_mem_tg C M H)].
    + right; exact strict_sing_empty.
Qed.
Lemma unitSetAt_regime : forall w,
  (w = 0 -> unitSetAt w ∈ P.prop C M) /\ (w <> 0 -> Families.Strict C M (unitSetAt w)).
Proof.
  intros [|w]; split; intros; try discriminate; try contradiction; [apply (unitSetAt_mem_typeU 0)|apply strict_sing_empty].
Qed.
Definition schoice a := if P.decide M (exists x, x ∈ a) then P.select M (fun x => x ∈ a) else a.
Lemma schoice_mem : forall a x, x ∈ a -> schoice a ∈ a.
Proof.
  intros a x hx; unfold schoice; destruct (P.decide M (exists x, x ∈ a)) as [he|hn].
  - apply (P.select_spec M); exact he.
  - exfalso; apply hn; exists x; exact hx.
Qed.
Lemma schoice_empty : schoice E = E.
Proof. unfold schoice; destruct (P.decide M (exists x, x ∈ E)) as [[x hx]|hn]; [exfalso; exact (P.not_mem_empty M H x hx)|reflexivity]. Qed.
End Derived.
End DependentPairs.
Print Assumptions DependentPairs.sigma_mem_typeU.
Print Assumptions DependentPairs.schoice_mem.
