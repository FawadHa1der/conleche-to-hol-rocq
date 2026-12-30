(** The singleton has two observable cases. When the eliminator can
    compute, the field has both a semantic witness and an equality
    connecting the original argument to its constructor form. *)
From Cancel Require Export Extra.
From Reach Require Focus Retract Separate.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Constants.
Context {W : Site}.

Lemma box_per R : PER R -> PER (Box W R).
Proof.
  intro P. constructor.
  - intros x y [[O [X Y]]|[p [q [X [Y Z]]]]].
    + left; auto.
    + right. exists q,p. exact (conj Y (conj X (test_flip P Z))).
  - intros x y z [[O [X Y]]|[p [q [X [[Y K] [U E]]]]]]
      [[_ [Y' Z]]|[q' [r [[Y' K'] [Z [V D]]]]]].
    + left; auto.
    + contradiction (Y _ Y').
    + contradiction (Y' _ Y).
    + pose proof (wh_unique Y Y') as e. inversion e; subst.
      right. exists p,r. split; [exact X|]. split; [exact Z|].
      split; [eapply per_trans; eauto|exact (VDF_trans E D)].
Qed.

Lemma box_stable R : Stable W B (Box W R).
Proof.
  intros x x' y S K [[O [X Y]]|[p [q [[X H] L]]]].
  - left; split; [exact O|]. split; [apply (headless_wh S); exact X|exact Y].
  - right. exists p,q. split; [|exact L]. split; [apply S; exact X|].
    exact (VDF_trans (VDF_symm K) H).
Qed.

Lemma box_code : decodeG W 1 B (Box W (sortG W 0)).
Proof.
  apply gc_box; [constructor|apply ext_refl|apply box_per, sortG_per|
    intros O x y X Y; left; auto|apply box_stable].
Qed.

Lemma box_sorted : sortG W 1 B B.
Proof.
  apply sortG_iff. exists (Box W (sortG W 0)).
  split; [apply box_code|]. split; [apply box_code|].
  split; [intros A D X; inversion X|].
  split; [intros A D X; inversion X|]. split; [reflexivity|apply tag_wh, same_refl].
Qed.

Lemma tagged p : eqw W p p prop -> exposes W (VApp C p) p.
Proof. intro H. split; [repeat constructor|exact (VHasType_app (tc Focus.known _) H)]. Qed.

Lemma mem_C : Mem W (VForallE prop B) C C.
Proof.
  apply mem_build. intros p q [X K]. apply (mem_ext box_code).
  right. exists p,q. split; [exact (tagged (VIsDefEq_refl_l K))|].
  split; [exact (tagged (VIsDefEq_refl_r K))|].
  split; [apply (mem_sort VLZero); exact X|exact K].
Qed.

Lemma motive_map u m n : vlevel_wf (arity W) u ->
  Mem W (motive u) m n -> forall x y, Term W B x y ->
  sortG W (evaluates W u) (VApp m x) (VApp m y).
Proof.
  intros w H x y T.
  assert (s : supp W B (VSort u) (S (evaluates W u))).
  { split; [split; [exact (site_wf W)|exists (VLSucc VLZero); exact (tb Focus.known _)]|].
    exists (VLSucc u). split; [exact (VHasType_sort _ _ _ _ w)|reflexivity]. }
  assert (d : Fiber W B (VSort u) (VSort u) (S (evaluates W u)))
    by (intros a b _; apply sortG_intro; reflexivity).
  apply (mem_pi s box_sorted d) in H. apply (mem_sort u).
  exact (per_left (arrowsG_per box_sorted d) H _ _ T).
Qed.

Lemma at_field m p :
  vinst0 (VApp (vlift m) (VApp C (VBVar 0))) p = VApp m (VApp C p).
Proof.
  change (VApp (vinst (vliftN 1 0 m) p 0) (VApp C (vliftN 0 0 p)) = VApp m (VApp C p)).
  rewrite vinst_vliftN_one, vliftN_zero. reflexivity.
Qed.

Lemma minor_map u m n f g : vlevel_wf (arity W) u ->
  Term W (motive u) m n -> Mem W (vinst0 minor m) f g ->
  forall p q, tested W prop (sortG W 0) p q ->
  Mem W (VApp m (VApp C p)) (VApp f p) (VApp g q).
Proof.
  intros w [M H] L p q [X E].
  pose (P := VApp (vlift m) (VApp C (VBVar 0))).
  assert (s : supp W prop P (evaluates W u)).
  { split; [split; [exact (site_wf W)|exists (VLSucc VLZero); apply VHasType_sort; exact I]|].
    exists u. split; [|reflexivity].
    exact (VHasType_app (VIsDefEq_weak prop (VEnvWF_closed Retract.wf) (VIsDefEq_refl_l H))
      (VHasType_app (tc Focus.known _) (VDF_bvar (VLookupZero prop (target W))))). }
  assert (d : Fiber W prop P P (evaluates W u)).
  { intros a b [A K]. unfold P. rewrite !at_field.
    apply (motive_map w M). split; [apply (mem_ext box_code)|exact (VDF_appDF (tc Focus.known _) K)].
    right. exists a,b. split; [exact (tagged (VIsDefEq_refl_l K))|].
    split; [exact (tagged (VIsDefEq_refl_r K))|]. split; [apply (mem_sort VLZero); exact A|exact K]. }
  change (Mem W (VForallE prop P) f g) in L.
  apply (mem_pi s (sortG_intro (W:=W) (u:=VLZero) eq_refl) d) in L.
  rewrite <- at_field. apply L. split; [apply (mem_sort VLZero); exact X|exact E].
Qed.


Definition result_ty m f x :=
  vinst0 (vinst (vinst (VApp (VBVar 2) (VBVar 0)) m 2) f 1) x.

Lemma result_eq m f x : result_ty m f x = VApp m x.
Proof.
  change (VApp (vinst (vinst (vliftN 2 0 m) f 1) x 0) (vliftN 0 0 x) = VApp m x).
  rewrite (@vinst_vliftN_gen m f 1 0 1) by lia.
  rewrite vinst_vliftN_one, vliftN_zero. reflexivity.
Qed.

Lemma stuck_rec u m f x : Headless x -> Headless (Retract.eliminate u m f x).
Proof.
  assert (t : Wh (VApp (VApp (VConst F [u]) m) f) (HReady f)) by repeat constructor.
  intros X h E. inversion E; subst;
    match goal with
    | Y : Wh (VApp (VApp (VConst F [u]) m) f) _ |- _ =>
      pose proof (wh_unique t Y) as K; inversion K; subst
    end. eapply X; eassumption.
Qed.

Lemma ready_rec u m f x p : exposes W x p ->
  Same (VApp f p) (Retract.eliminate u m f x).
Proof. intros [H _]. apply same_sym, same_step; [repeat constructor|exact H]. Qed.

Lemma rec_congr u v m n f g x y :
  eqw W (VConst F [u]) (VConst F [v]) (recTy u) ->
  eqw W m n (motive u) -> eqw W f g (vinst0 minor m) ->
  eqw W x y B ->
  eqw W (Retract.eliminate u m f x) (Retract.eliminate v n g y) (VApp m x).
Proof.
  intros R M L X. rewrite <- (result_eq m f x).
  exact (VDF_appDF (VDF_appDF (VDF_appDF R M) L) X).
Qed.

Lemma mem_F u v : vlevel_wf (arity W) u ->
  eqw W (VConst F [u]) (VConst F [v]) (recTy u) ->
  Mem W (recTy u) (VConst F [u]) (VConst F [v]).
Proof.
  intros w R. apply mem_build. intros m n [M H].
  apply mem_build. intros f g [L J].
  apply mem_build. intros x y [T E].
  change (Mem W (result_ty m f x) (Retract.eliminate u m f x) (Retract.eliminate v n g y)).
  rewrite result_eq. change (Mem W B x y) in T. apply (mem_ext box_code) in T.
  destruct T as [[O [X Y]]|[p [q [X [Y P]]]]].
  - apply mem_neutral; [exact O| |]; apply stuck_rec; assumption.
  - pose proof (proj2 X) as xp.
    assert (tx : Term W B x (VApp C p)).
    { split; [apply (mem_ext box_code)|exact xp].
      right. exists p,p. split; [exact X|].
      split; [exact (tagged (VIsDefEq_refl_l (proj2 P)))|exact (test_left (sortG_per _) P)]. }
    pose proof (motive_map w M tx) as D.
    pose proof (rec_congr R H J E) as top.
    assert (left : eqw W (VApp f p) (Retract.eliminate u m f x) (VApp m x)).
    { apply VDF_symm. eapply VDF_trans.
      - exact (rec_congr (VIsDefEq_refl_l R) (VIsDefEq_refl_l H) (VIsDefEq_refl_l J) xp).
      - exact (VDF_defeqDF (VDF_symm (VDF_appDF (VIsDefEq_refl_l H) xp))
          (iota_at w (VIsDefEq_refl_l H) (VIsDefEq_refl_l J) (VIsDefEq_refl_l (proj2 P)))). }
    pose proof (VDF_appDF J (proj2 P)) as low.
    change (eqw W (VApp f p) (VApp g q)
      (vinst0 (VApp (vlift m) (VApp C (VBVar 0))) p)) in low.
    rewrite at_field in low.
    pose proof (VDF_defeqDF (VDF_symm (VDF_appDF (VIsDefEq_refl_l H) xp)) low) as bot.
    pose proof (VDF_trans (VDF_symm bot) (VDF_trans left top)) as right.
    pose proof (mem_per D) as per.
    refine (mem_stable (ready_rec u m f X) left _).
    apply (per_sym per). refine (mem_stable (ready_rec v n g Y) right _).
    apply (per_sym per). apply (mem_eq D).
    exact (minor_map w (conj M H) L P).
Qed.

Lemma constants a ci us vs :
  venv_constants model a = Some ci ->
  Forall (vlevel_wf (arity W)) us -> Forall (vlevel_wf (arity W)) vs ->
  length us = vc_uvars ci -> Forall2 vlevel_equiv us vs ->
  Mem W (vinstL us (vc_type ci)) (VConst a us) (VConst a vs).
Proof.
  intros k h l n E.
  pose proof (@VDF_constDF model (arity W) (target W) a ci us vs k h l n E) as D.
  destruct (Separate.cases k) as [[-> ->]|[[-> ->]|[-> ->]]].
  - destruct us as [|u [|i rest]]; try discriminate. inversion h; subst.
    inversion E; subst. match goal with
    | H : Forall2 _ [] _ |- _ => inversion H; subst
    end. eapply mem_F; eassumption.
  - destruct us; [|discriminate]. inversion E; subst. apply mem_C.
  - destruct us; [|discriminate]. inversion E; subst.
    apply (mem_sort (VLSucc VLZero)). apply box_sorted.
Qed.
End Constants.

Print Assumptions box_per.
Print Assumptions box_stable.
Print Assumptions box_code.
Print Assumptions box_sorted.
Print Assumptions tagged.
Print Assumptions mem_C.
Print Assumptions motive_map.
Print Assumptions at_field.
Print Assumptions minor_map.
Print Assumptions result_eq.
Print Assumptions stuck_rec.
Print Assumptions ready_rec.
Print Assumptions rec_congr.
Print Assumptions mem_F.
Print Assumptions constants.
