(** Quot.lift's strict-universe firing branch derives its parameters from
    graded spines. The constructor may be instantiated at a different level;
    no level equality or argument-fit premise is smuggled into that branch. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Quotient Syntax Denotes
  Semantics BasisSyntax Frontend SpineModel QuotIota.
Import ListNotations.
Set Implicit Arguments.
Module QuotIotaSound.
Module B := BasisSyntax.
Module Q := Quotients.
Section Values.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Lemma positive_quotient_no_point : forall u A R q,
  q ∈ˢ @Q.quotSet V C M H (S u) A R -> q <> pt.
Proof.
  intros u A R q hq he.
  destruct (@Q.quotClass_surj V C M H (S u) A R q hq) as [a [ha hqa]].
  rewrite he in hqa; exact (@P.pt_ne_kpair V C M H (P.empty C M) (@Q.qclass V C M H A R a) hqa).
Qed.
Lemma lift_spine_domains : forall u v A R D f h q,
  SpineModel.Slots (@Q.quotLiftV V C M H u v) [A;R;D;f;h;q] ->
  SpineModel.apps (@Q.quotLiftV V C M H u v) [A;R;D;f;h;q] <> pt ->
  A ∈ˢ typeU u /\ R ∈ˢ @Q.relSpace V C M H A /\ D ∈ˢ typeU v /\
  f ∈ˢ piV A (fun _ => D) /\ h ∈ˢ @Q.quotInvSpace V C M H A R f /\
  q ∈ˢ @Q.quotSet V C M H u A R.
Proof.
  intros u v A R D f h q hs hn.
  pose proof (@Q.quotLiftV_mem V C M H u v) as ht.
  destruct (@SpineModel.slots_typed_cons V ST _ _ _ _ _ hs hn ht) as [hA [s1 [t1 n1]]].
  destruct (@SpineModel.slots_typed_cons V ST _ _ _ _ _ s1 n1 t1) as [hR [s2 [t2 n2]]].
  destruct (@SpineModel.slots_typed_cons V ST _ _ _ _ _ s2 n2 t2) as [hD [s3 [t3 n3]]].
  destruct (@SpineModel.slots_typed_cons V ST _ _ _ _ _ s3 n3 t3) as [hf [s4 [t4 n4]]].
  destruct (@SpineModel.slots_typed_cons V ST _ _ _ _ _ s4 n4 t4) as [hh [s5 [t5 n5]]].
  destruct (@SpineModel.slots_typed_cons V ST _ _ _ _ _ s5 n5 t5) as [hq _].
  exact (conj hA (conj hR (conj hD (conj hf (conj hh hq))))).
Qed.
Lemma mk_spine_domains : forall u A R a,
  SpineModel.Slots (@Q.quotMkV V C M H u) [A;R;a] ->
  SpineModel.apps (@Q.quotMkV V C M H u) [A;R;a] <> pt ->
  A ∈ˢ typeU u /\ R ∈ˢ @Q.relSpace V C M H A /\ a ∈ˢ A.
Proof.
  intros u A R a hs hn; pose proof (@Q.quotMkV_mem V C M H u) as ht.
  destruct (@SpineModel.slots_typed_cons V ST _ _ _ _ _ hs hn ht) as [hA [s1 [t1 n1]]].
  destruct (@SpineModel.slots_typed_cons V ST _ _ _ _ _ s1 n1 t1) as [hR [s2 [t2 n2]]].
  destruct (@SpineModel.slots_typed_cons V ST _ _ _ _ _ s2 n2 t2) as [ha _]; auto.
Qed.
Theorem strict_spine_law : forall u v u' A R D f h A' R' a,
  let q := SpineModel.apps (@Q.quotMkV V C M H u') [A';R';a] in
  SpineModel.Slots (@Q.quotLiftV V C M H (S u) v) [A;R;D;f;h;q] ->
  SpineModel.apps (@Q.quotLiftV V C M H (S u) v) [A;R;D;f;h;q] <> pt ->
  SpineModel.Slots (@Q.quotMkV V C M H u') [A';R';a] ->
  SpineModel.apps (@Q.quotLiftV V C M H (S u) v) [A;R;D;f;h;q] =
    SpineModel.apps (@QuotIota.liftTower V C M H (S u) v) [A;R;D;f;h;a] /\
  SpineModel.Slots (@QuotIota.liftTower V C M H (S u) v) [A;R;D;f;h;a].
Proof.
  intros u v u' A R D f h A' R' a q hs hn hc.
  destruct (@lift_spine_domains (S u) v A R D f h q hs hn) as [hA [hR [hD [hf [hh hq]]]]].
  pose proof (@positive_quotient_no_point u A R q hq) as hqn.
  destruct (@mk_spine_domains u' A' R' a hc hqn) as [hA' [hR' ha]].
  assert (heq : q = @Q.quotClass V C M H u' A' R' a).
  { unfold q; cbn [SpineModel.apps]; exact (@Q.quotMkV_app V C M H u' A' R' a hA' hR' ha). }
  assert (hu' : u' <> 0).
  { intro hu; subst u'; rewrite heq in hqn; exact (hqn eq_refl). }
  rewrite heq in hq.
  destruct (@Q.quotClass_of_mem_pos V C M H (S u) u' A R A' R' a
    ltac:(discriminate) hu' ha hq) as [haA he].
  split.
  - cbn [SpineModel.apps]; rewrite heq; unfold ST in *.
    rewrite (@Q.quotLiftV_app V C M H (S u) v A R D f h hA hR hD hf hh),he.
    rewrite (@Q.quotLiftR_beta V C M H (S u) A R f a hA haA (@Q.quotInv_of_mem V C M H A R f h hh)).
    symmetry; exact (@QuotIota.liftTower_app V C M H (S u) v A R D f h a hA hR hD hf hh haA).
  - exact (@QuotIota.liftTower_slots V C M H (S u) v A R D f h a hA hR hD hf hh haA).
Qed.
End Values.
Section Expressions.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Variable (env : Env) (m : EnvModel env).
Hypothesis find_quot : Env_find env quotName = Some B.quotRaw.
Hypothesis find_mk : Env_find env quotMkName = Some B.quotMkRaw.
Hypothesis find_eq : Env_find env eqName = Some eqCI.
Hypothesis find_lift : Env_find env quotLiftName = Some B.quotLiftStored.
Hypothesis find_ind : Env_find env quotIndName = Some B.quotIndStored.
Hypothesis find_sound : Env_find env quotSoundName = Some B.quotSoundRaw.
Hypothesis val_mk : forall psi, em_cval m quotMkName psi = @Q.quotMkV V C M H (psi uParamName).
Hypothesis val_lift : forall psi, em_cval m quotLiftName psi = @Q.quotLiftV V C M H (psi uParamName) (psi vParamName).
Lemma lift_head : forall phi rho u v,
  interp (em_cval m) env phi rho (EConst quotLiftName [u;v]) =
    @Q.quotLiftV V C M H (Level_eval phi u) (Level_eval phi v).
Proof. intros; cbn [interp]; rewrite find_lift,val_lift; reflexivity. Qed.
Lemma mk_head : forall phi rho u,
  interp (em_cval m) env phi rho (EConst quotMkName [u]) = @Q.quotMkV V C M H (Level_eval phi u).
Proof. intros; cbn [interp]; rewrite find_mk,val_mk; reflexivity. Qed.
Theorem lift_red_sound_pos : forall phi Gamma u v u' A R D f h A' R' a,
  RedSem m phi Gamma
    (mkAppN (EConst quotLiftName [LSucc u;v])
      [A;R;D;f;h;mkAppN (EConst quotMkName [u']) [A';R';a]])
    (mkAppN (instL [uParamName;vParamName] [LSucc u;v] QuotIota.liftRhs) [A;R;D;f;h;a]).
Proof.
  intros phi Gamma u v u' A R D f h A' R' a rho hsat hw hn.
  destruct (@SpineModel.wellDenoted_spine_inv V ST (em_cval m) env phi
    [A;R;D;f;h;mkAppN (EConst quotMkName [u']) [A';R';a]] (EConst quotLiftName [LSucc u;v]) rho hw)
    as [_ [hwargs hs]].
  assert (hwm : WellDenoted (em_cval m) env phi rho (mkAppN (EConst quotMkName [u']) [A';R';a])).
  { apply (proj1 (Forall_forall _ _) hwargs); simpl; tauto. }
  destruct (@SpineModel.wellDenoted_spine_inv V ST (em_cval m) env phi
    [A';R';a] (EConst quotMkName [u']) rho hwm) as [_ [hwctor hc]].
  rewrite lift_head in hs; rewrite mk_head in hc.
  rewrite SpineModel.interp_apps,lift_head in hn.
  cbn [map Level_eval] in hs,hc,hn.
  rewrite SpineModel.interp_apps,mk_head in hs,hn; cbn [map] in hs,hn.
  destruct (@strict_spine_law V C M H (Level_eval phi u) (Level_eval phi v) (Level_eval phi u')
    (interp (em_cval m) env phi rho A) (interp (em_cval m) env phi rho R)
    (interp (em_cval m) env phi rho D) (interp (em_cval m) env phi rho f)
    (interp (em_cval m) env phi rho h) (interp (em_cval m) env phi rho A')
    (interp (em_cval m) env phi rho R') (interp (em_cval m) env phi rho a) hs hn hc) as [he hslots].
  set (rhs := instL [uParamName;vParamName] [LSucc u;v] QuotIota.liftRhs).
  assert (hwr : WellDenoted (em_cval m) env phi rho rhs).
  { unfold rhs; rewrite (@WellDenoted_instL V ST (em_cval m) (@em_cval_congr V ST env m)).
    apply (@QuotIota.rhs_wellDenoted V C M H env m find_quot find_mk find_eq find_lift find_ind find_sound).
    left; reflexivity. }
  assert (hr : interp (em_cval m) env phi rho rhs =
    @QuotIota.liftTower V C M H (S (Level_eval phi u)) (Level_eval phi v)).
  { unfold rhs; rewrite (@interp_instL V ST (em_cval m) (@em_cval_congr V ST env m)).
    rewrite (@QuotIota.lift_rhs_interp V C M H env m find_eq); reflexivity. }
  split.
  - apply SpineModel.wellDenoted_spine_of_slots; [exact hwr| |rewrite hr; exact hslots].
    apply Forall_forall; intros x hx.
    simpl in hx; destruct hx as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
      first [solve [apply (proj1 (Forall_forall _ _) hwargs); simpl; tauto]
        |solve [apply (proj1 (Forall_forall _ _) hwctor); simpl; tauto]].
  - rewrite !SpineModel.interp_apps,hr,lift_head; cbn [map Level_eval].
    rewrite SpineModel.interp_apps,mk_head; exact he.
Qed.
End Expressions.
Section ProofValued.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Variable (env : Env) (m : EnvModel env).
Hypothesis find_ind : Env_find env quotIndName = Some B.quotIndStored.
Hypothesis val_ind : forall psi, em_cval m quotIndName psi = @Q.quotIndV V C M.
Lemma ind_spine_is_point : forall phi rho u args,
  interp (em_cval m) env phi rho (mkAppN (EConst quotIndName [u]) args) = pt.
Proof.
  intros; rewrite SpineModel.interp_apps; cbn [interp]; rewrite find_ind,val_ind.
  assert (hp : @Q.quotIndV V C M = @pt V ST) by reflexivity.
  rewrite hp; apply SpineModel.apps_pt.
Qed.
(** The source reduction judgment is demanded only off the proof point.
    Quot.ind's value is always that point; its RHS grading at typed arguments
    is established separately by QuotIota.ind_rule_law. *)
Theorem ind_red_sound : forall phi Gamma u args reduct,
  RedSem m phi Gamma (mkAppN (EConst quotIndName [u]) args) reduct.
Proof.
  intros phi Gamma u args reduct rho hs hw hn; exfalso.
  apply hn; apply ind_spine_is_point.
Qed.
End ProofValued.
End QuotIotaSound.
Print Assumptions QuotIotaSound.strict_spine_law.
Print Assumptions QuotIotaSound.lift_red_sound_pos.
Print Assumptions QuotIotaSound.ind_red_sound.
