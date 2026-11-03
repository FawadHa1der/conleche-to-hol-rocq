(** Actual constructor-telescope support assembly, following
    Semantics/Inductives/TeleAcc.lean. Bounds ignore recursive fields only
    under the explicit ordinary-slot agreement invariant supplied by U4.
    No additional choice or extensionality axiom is required here. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Syntax Denotes Semantics HoleMono HoleAcc.
Import ListNotations.
Unset Implicit Arguments.
Module TelescopeAccessibility.
Module HM := HoleMonotonicity.
Module HA := HoleAccessibility.
Module F := Families.
Section Derived.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Local Notation "x ∈ y" := (P.mem C x y) (at level 50).
Local Notation E := (P.empty C M).
Local Notation U := (P.unit C M).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Definition guardU w s := if P.decide M (HA.SmallAt C M w s) then s else E.
Lemma guardU_mem : forall w, w <> 0 -> forall s, guardU w s ∈ P.tg C M w.
Proof. intros w hw s; unfold guardU; destruct (P.decide M _); [auto|apply (F.empty_mem_tg C M H)]. Qed.
Lemma guardU_eq : forall w s, HA.SmallAt C M w s -> guardU w s = s.
Proof. intros w s hs; unfold guardU; destruct (P.decide M _); congruence. Qed.
Definition tagU x y := P.union C (P.pair C (P.image C (P.kpair C E) x) (P.image C (P.kpair C U) y)).
Lemma mem_tagU : forall p x y, p ∈ tagU x y <->
  (exists b, b ∈ x /\ p = P.kpair C E b) \/ (exists b, b ∈ y /\ p = P.kpair C U b).
Proof.
  intros p x y; unfold tagU; rewrite (P.union_spec H); split.
  - intros [s [hs hp]]; apply (P.pair_spec H) in hs as [-> | ->]; apply (P.image_spec H) in hp as [b [hb ->]]; [left|right]; exists b; auto.
  - intros [[b [hb ->]]|[b [hb ->]]].
    + exists (P.image C (P.kpair C E) x); split; [apply (P.pair_spec H); auto|apply (P.image_spec H); exists b; auto].
    + exists (P.image C (P.kpair C U) y); split; [apply (P.pair_spec H); auto|apply (P.image_spec H); exists b; auto].
Qed.
Lemma tagU_left : forall x y b, b ∈ x -> P.kpair C E b ∈ tagU x y.
Proof. intros; apply mem_tagU; left; eauto. Qed.
Lemma tagU_right : forall x y b, b ∈ y -> P.kpair C U b ∈ tagU x y.
Proof. intros; apply mem_tagU; right; eauto. Qed.
Lemma unit_ne_empty : U <> E.
Proof. intro he; pose proof (proj2 (P.mem_sing H (P.pt C M) (P.pt C M)) eq_refl) as hp; change (P.pt C M ∈ U) in hp; rewrite he in hp; exact (P.not_mem_empty M H _ hp). Qed.
Lemma tagU_mem : forall w, w <> 0 -> forall x y, x ∈ P.tg C M w -> y ∈ P.tg C M w -> tagU x y ∈ P.tg C M w.
Proof.
  intros w hw x y hx hy; pose proof (@P.tg_positive V C M H w hw) as ht.
  assert (he : E ∈ P.tg C M w) by apply (F.empty_mem_tg C M H).
  assert (hu : U ∈ P.tg C M w) by (apply (P.tg_sing_mem M H); [exact ht|apply (HA.small_pt C M H); exact hw]).
  unfold tagU; apply (P.tg_union_mem M H); [exact ht|apply (P.tg_pair_mem M H); [exact ht| |]].
  - apply (P.tg_image_mem M H); [exact ht|exact hx|]; intros z hz.
    apply (P.tg_kpair_mem M H); [exact ht|exact he|exact (@P.tg_trans V C _ x z ht hx hz)].
  - apply (P.tg_image_mem M H); [exact ht|exact hy|]; intros z hz.
    apply (P.tg_kpair_mem M H); [exact ht|exact hu|exact (@P.tg_trans V C _ y z ht hy hz)].
Qed.
Variables (cval : Name -> (Name -> nat) -> V) (env : Env) (phi : Name -> nat).
Fixpoint teleBound w (ord : nat -> bool) (af : nat -> (nat -> V) -> V) l fs rho :=
  match fs with
  | [] => E
  | f::fs => tagU (guardU w (af l rho))
    (if ord l then P.union C (P.image C (fun a => teleBound w ord af (S l) fs (push a rho))
      (guardU w (interp cval env phi rho f))) else teleBound w ord af (S l) fs (push E rho))
  end.
Lemma teleBound_mem : forall w, w <> 0 -> forall ord af fs l rho, teleBound w ord af l fs rho ∈ P.tg C M w.
Proof.
  intros w hw ord af fs; induction fs as [|f fs ih]; intros l rho; simpl; [apply (F.empty_mem_tg C M H)|].
  apply tagU_mem; [exact hw|apply guardU_mem; exact hw|]; destruct (ord l); [|apply ih].
  apply (P.tg_union_mem M H); [apply (P.tg_positive M H); exact hw|].
  apply (P.tg_image_mem M H); [apply (P.tg_positive M H); exact hw|apply guardU_mem; exact hw|].
  intros; apply ih.
Qed.
Definition TAgr k (ord : nat -> bool) l (rho rho' : nat -> V) := forall i,
  (i < l -> ord (l-1-i) = true -> rho i = rho' i) /\ (l+k <= i -> rho i = rho' i).
Lemma tagr_refl : forall k ord l rho, TAgr k ord l rho rho.
Proof. intros k ord l rho i; auto. Qed.
Lemma tagr_push_same : forall k ord l rho rho', TAgr k ord l rho rho' -> forall a, TAgr k ord (S l) (push a rho) (push a rho').
Proof.
  intros k ord l rho rho' h a [|i]; simpl; [auto|split].
  - intros hi ho; apply (proj1 (h i)); [lia|replace (l-0-S i) with (l-1-i) in ho by lia; exact ho].
  - intros hi; apply (proj2 (h i)); lia.
Qed.
Lemma tagr_push_nonord : forall k ord l rho rho', TAgr k ord l rho rho' -> ord l = false -> forall a b, TAgr k ord (S l) (push a rho) (push b rho').
Proof.
  intros k ord l rho rho' h ho a b [|i]; simpl; split.
  - intros _ hh; rewrite !Nat.sub_0_r in hh; congruence.
  - lia.
  - intros hi hh; apply (proj1 (h i)); [lia|replace (l-0-S i) with (l-1-i) in hh by lia; exact hh].
  - intros hi; apply (proj2 (h i)); lia.
Qed.
Definition OrdinaryReadings k ord l fs := forall i f, nth_error fs i = Some f -> ord (l+i) = true ->
  forall rho rho', TAgr k ord (l+i) rho rho' -> interp cval env phi rho f = interp cval env phi rho' f.
Lemma ordinaryReadings_tail : forall k ord l f fs, OrdinaryReadings k ord l (f::fs) -> OrdinaryReadings k ord (S l) fs.
Proof.
  intros k ord l f fs hf i g hg ho rho rho' hr; unfold OrdinaryReadings in hf.
  assert (he : S l+i = l+S i) by lia; rewrite he in ho,hr; exact (hf (S i) g hg ho rho rho' hr).
Qed.
Theorem teleBound_agr : forall w k ord af,
  (forall l rho rho', TAgr k ord l rho rho' -> af l rho = af l rho') ->
  forall fs l, OrdinaryReadings k ord l fs -> forall rho rho', TAgr k ord l rho rho' ->
  teleBound w ord af l fs rho = teleBound w ord af l fs rho'.
Proof.
  intros w k ord af haf fs; induction fs as [|f fs ih]; intros l hf rho rho' hr; [reflexivity|].
  simpl; rewrite (haf l rho rho' hr); f_equal; destruct (ord l) eqn:ho.
  - assert (he : interp cval env phi rho f = interp cval env phi rho' f).
    { apply (hf 0 f eq_refl); rewrite Nat.add_0_r; assumption. }
    rewrite he; f_equal; apply (P.image_congr H); intros a ha.
    apply ih; [eapply ordinaryReadings_tail; exact hf|apply tagr_push_same; exact hr].
  - apply ih; [eapply ordinaryReadings_tail; exact hf|apply tagr_push_same; exact hr].
Qed.
Fixpoint TeleAccP w af l q r fs : Prop := match fs with
  | [] => True
  | f::fs => HA.AccOn C M H cval env phi w q r (af l) f /\
    HA.SizeOn C M w r (af l) /\
    (forall rho rho0, r rho rho0 -> HA.SmallAt C M w (interp cval env phi rho f)) /\
    TeleAccP w af (S l) (HA.shiftQ q) (HA.underBoth C M H cval env phi r f) fs
  end.
Theorem teleBound_support : forall w k ord af,
  (forall l rho rho', TAgr k ord l rho rho' -> af l rho = af l rho') ->
  forall fs l q r, OrdinaryReadings k ord l fs -> TeleAccP w af l q r fs ->
  forall rho, r rho rho -> forall xs, HM.SpineFit cval env phi rho fs xs ->
  exists b (g : V -> HA.Occ), F.Subset C b (teleBound w ord af l fs rho) /\
    (forall j, j ∈ b -> HA.Adm q (g j) /\ HA.Holds C M H rho (g j)) /\
    forall rho', r rho rho' -> (forall j, j ∈ b -> HA.Holds C M H rho' (g j)) -> HM.SpineFit cval env phi rho' fs xs.
Proof.
  intros w k ord af haf fs; induction fs as [|f fs ih]; intros l q r hread hp rho hr xs hfit.
  - exists E,(fun _ => (0,([],E))); split; [apply F.subset_refl|split].
    + intros j hj; exfalso; exact (P.not_mem_empty M H _ hj).
    + intros rho' hr' hh; destruct xs; [exact I|contradiction].
  - destruct hp as [hacc [hsz [hdom hrest]]]; destruct xs as [|a xs]; [contradiction|]; destruct hfit as [ha hfit].
    assert (haw : HA.SmallAt C M w a).
    { intros hw; eapply (@P.tg_trans V C); [apply (P.tg_positive M H); exact hw|apply (hdom rho rho hr hw)|exact ha]. }
    destruct (hacc rho rho hr a haw ha) as [b0 [g0 [hb0 [hg0 hs0]]]].
    assert (hra : HA.underBoth C M H cval env phi r f (push a rho) (push a rho)).
    { exists a,rho,rho; repeat split; auto. }
    pose proof (ordinaryReadings_tail k ord l f fs hread) as hread'.
    destruct (ih (S l) (HA.shiftQ q) (HA.underBoth C M H cval env phi r f) hread' hrest (push a rho) hra xs hfit)
      as [b1 [g1 [hb1 [hg1 hs1]]]].
    assert (hne : forall b, b ∈ b1 -> fst (g1 b) <> 0).
    { intros b hb; exact (proj1 (HA.adm_shift_down q (g1 b) (proj1 (hg1 b hb)))). }
    set (g := fun p => if P.decide M (P.sfst C M p = E) then g0 (P.ssnd C M p) else HA.down (g1 (P.ssnd C M p))).
    assert (gleft : forall b, g (P.kpair C E b) = g0 b).
    { intro b; unfold g; rewrite (P.sfst_kpair M H),(P.ssnd_kpair M H); destruct (P.decide M (E=E)); congruence. }
    assert (gright : forall b, g (P.kpair C U b) = HA.down (g1 b)).
    { intro b; unfold g; rewrite (P.sfst_kpair M H),(P.ssnd_kpair M H); destruct (P.decide M (U=E)); [exfalso; apply unit_ne_empty; assumption|reflexivity]. }
    exists (tagU b0 b1),g; split.
    + intros p hp; apply mem_tagU in hp as [[b [hb ->]]|[b [hb ->]]]; simpl.
      * apply tagU_left; rewrite (guardU_eq w (af l rho) (hsz rho rho hr)); apply hb0; exact hb.
      * apply tagU_right; destruct (ord l) eqn:ho.
        -- apply (P.union_spec H); exists (teleBound w ord af (S l) fs (push a rho)); split.
           ++ apply (P.image_spec H); exists a; split; [rewrite (guardU_eq w _ (hdom rho rho hr)); exact ha|reflexivity].
           ++ apply hb1; exact hb.
        -- rewrite <- (teleBound_agr w k ord af haf fs (S l) hread' (push a rho) (push E rho)).
           ++ apply hb1; exact hb.
           ++ apply tagr_push_nonord; [apply tagr_refl|exact ho].
    + split.
      * intros p hp; apply mem_tagU in hp as [[b [hb ->]]|[b [hb ->]]].
        -- rewrite gleft; exact (hg0 b hb).
        -- rewrite gright; split.
           ++ exact (proj2 (HA.adm_shift_down q (g1 b) (proj1 (hg1 b hb)))).
           ++ apply (proj1 (HA.holds_push_down C M H rho a (g1 b) (hne b hb))); exact (proj2 (hg1 b hb)).
      * intros rho' hr' hh; assert (ha' : a ∈ interp cval env phi rho' f).
        { apply (hs0 rho' hr'); intros b hb; pose proof (hh _ (tagU_left b0 b1 b hb)) as hg; rewrite gleft in hg; exact hg. }
        split; [exact ha'|apply (hs1 (push a rho'))].
        -- exists a,rho,rho'; repeat split; auto.
        -- intros b hb; apply (proj2 (HA.holds_push_down C M H rho' a (g1 b) (hne b hb))).
           pose proof (hh _ (tagU_right b0 b1 b hb)) as hg; rewrite gright in hg; exact hg.
Qed.
Fixpoint underBothTele r fs := match fs with [] => r | f::fs => underBothTele (HA.underBoth C M H cval env phi r f) fs end.
Lemma underBothTele_consList : forall fs r rho rho' xs, r rho rho' -> HM.SpineFit cval env phi rho fs xs -> HM.SpineFit cval env phi rho' fs xs ->
  underBothTele r fs (HM.consList xs rho) (HM.consList xs rho').
Proof.
  induction fs as [|f fs ih]; intros r rho rho' [|a xs] hr hf hf'; simpl in *; try contradiction; [exact hr|].
  destruct hf as [ha hf], hf' as [ha' hf']; apply ih; [exists a,rho,rho'; repeat split; auto|exact hf|exact hf'].
Qed.
End Derived.
End TelescopeAccessibility.
Print Assumptions TelescopeAccessibility.teleBound_support.
Print Assumptions TelescopeAccessibility.teleBound_mem.
