(** Quot.lift computation for either a strict carrier or actual full constructor
    domain certificates. The latter covers the Prop universe. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Quotient Syntax Denotes Semantics
  BasisSyntax Frontend SpineModel QuotIota QuotIotaSound.
Import ListNotations.
Unset Implicit Arguments.
Module SourceQuotSpines.
Module B := BasisSyntax.
Module Q := Quotients.
Section Values.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Theorem law : forall u v u' A R D f h A' R' a,
  let q := SpineModel.apps (@Q.quotMkV V C M H u') [A';R';a] in
  SpineModel.Slots (@Q.quotLiftV V C M H u v) [A;R;D;f;h;q] ->
  SpineModel.apps (@Q.quotLiftV V C M H u v) [A;R;D;f;h;q]<>pt ->
  SpineModel.Slots (@Q.quotMkV V C M H u') [A';R';a] ->
  (u<>0 \/ (u'=u /\ A' ∈ˢ typeU u' /\ R' ∈ˢ @Q.relSpace V C M H A' /\ a ∈ˢ A')) ->
  SpineModel.apps (@Q.quotLiftV V C M H u v) [A;R;D;f;h;q]=
    SpineModel.apps (@QuotIota.liftTower V C M H u v) [A;R;D;f;h;a] /\
  SpineModel.Slots (@QuotIota.liftTower V C M H u v) [A;R;D;f;h;a].
Proof.
  intros u v u' A R D f h A' R' a q hs hn hc [hp|[he [hA' [hR' ha]]]].
  - destruct u as [|u]; [contradiction|].
    exact (@QuotIotaSound.strict_spine_law V C M H u v u' A R D f h A' R' a hs hn hc).
  - subst u'; destruct (@QuotIotaSound.lift_spine_domains V C M H u v A R D f h q hs hn)
      as [hA [hR [hD [hf [hh hq]]]]].
    destruct (@QuotIota.lift_rule_equation V C M H u v A R D f h A' R' a hA hR hD hf hh hA' hR' ha hq)
      as [he haA].
    split; [exact he|exact (@QuotIota.liftTower_slots V C M H u v A R D f h a hA hR hD hf hh haA)].
Qed.
End Values.
Section Expressions.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Variable (env : Env) (m : EnvModel env).
Hypothesis find_quot : Env_find env quotName=Some B.quotRaw.
Hypothesis find_mk : Env_find env quotMkName=Some B.quotMkRaw.
Hypothesis find_eq : Env_find env eqName=Some eqCI.
Hypothesis find_lift : Env_find env quotLiftName=Some B.quotLiftStored.
Hypothesis find_ind : Env_find env quotIndName=Some B.quotIndStored.
Hypothesis find_sound : Env_find env quotSoundName=Some B.quotSoundRaw.
Hypothesis val_mk : forall psi, em_cval m quotMkName psi=@Q.quotMkV V C M H (psi uParamName).
Hypothesis val_lift : forall psi, em_cval m quotLiftName psi=@Q.quotLiftV V C M H (psi uParamName) (psi vParamName).
Let cv := em_cval m.
Theorem reduction : forall phi rho u v u' A R D f h A' R' a,
  let term := mkAppN (EConst quotLiftName [u;v]) [A;R;D;f;h;mkAppN (EConst quotMkName [u']) [A';R';a]] in
  let reduct := mkAppN (instL [uParamName;vParamName] [u;v] QuotIota.liftRhs) [A;R;D;f;h;a] in
  WellDenoted cv env phi rho term -> interp cv env phi rho term<>pt ->
  (Level_eval phi u<>0 \/ (Level_eval phi u'=Level_eval phi u /\
    interp cv env phi rho A' ∈ˢ typeU (Level_eval phi u') /\
    interp cv env phi rho R' ∈ˢ @Q.relSpace V C M H (interp cv env phi rho A') /\
    interp cv env phi rho a ∈ˢ interp cv env phi rho A')) ->
  WellDenoted cv env phi rho reduct /\ interp cv env phi rho term=interp cv env phi rho reduct.
Proof.
  intros phi rho u v u' A R D f h A' R' a term reduct hw hn hg.
  unfold term in hw,hn |- *; unfold reduct.
  destruct (@SpineModel.wellDenoted_spine_inv V ST cv env phi
    [A;R;D;f;h;mkAppN (EConst quotMkName [u']) [A';R';a]] (EConst quotLiftName [u;v]) rho hw)
    as [_ [hwargs hs]].
  assert (hwm : WellDenoted cv env phi rho (mkAppN (EConst quotMkName [u']) [A';R';a])).
  { apply (proj1 (Forall_forall _ _) hwargs); simpl; tauto. }
  destruct (@SpineModel.wellDenoted_spine_inv V ST cv env phi [A';R';a] (EConst quotMkName [u']) rho hwm)
    as [_ [hwctor hc]].
  assert (hlift : forall phi rho u v, interp cv env phi rho (EConst quotLiftName [u;v])=
    @Q.quotLiftV V C M H (Level_eval phi u) (Level_eval phi v)).
  { exact (@QuotIotaSound.lift_head V C M H env m find_lift val_lift). }
  assert (hmk : forall phi rho u, interp cv env phi rho (EConst quotMkName [u])=@Q.quotMkV V C M H (Level_eval phi u)).
  { exact (@QuotIotaSound.mk_head V C M H env m find_mk val_mk). }
  rewrite hlift in hs; rewrite hmk in hc; rewrite SpineModel.interp_apps,hlift in hn.
  cbn [map] in hs,hc,hn; rewrite SpineModel.interp_apps,hmk in hs,hn; cbn [map] in hs,hn.
  destruct (@law V C M H (Level_eval phi u) (Level_eval phi v) (Level_eval phi u')
    (interp cv env phi rho A) (interp cv env phi rho R) (interp cv env phi rho D)
    (interp cv env phi rho f) (interp cv env phi rho h) (interp cv env phi rho A')
    (interp cv env phi rho R') (interp cv env phi rho a) hs hn hc hg) as [he hslots].
  set (rhs := instL [uParamName;vParamName] [u;v] QuotIota.liftRhs).
  assert (hwr : WellDenoted cv env phi rho rhs).
  { unfold rhs; rewrite (@WellDenoted_instL V ST cv (@em_cval_congr V ST env m)).
    apply (@QuotIota.rhs_wellDenoted V C M H env m find_quot find_mk find_eq find_lift find_ind find_sound).
    left; reflexivity. }
  assert (hr : interp cv env phi rho rhs=@QuotIota.liftTower V C M H (Level_eval phi u) (Level_eval phi v)).
  { unfold rhs; rewrite (@interp_instL V ST cv (@em_cval_congr V ST env m)).
    rewrite (@QuotIota.lift_rhs_interp V C M H env m find_eq); reflexivity. }
  split.
  - apply SpineModel.wellDenoted_spine_of_slots; [exact hwr| |rewrite hr; exact hslots].
    apply Forall_forall; intros x hx; simpl in hx; destruct hx as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
      first [solve [apply (proj1 (Forall_forall _ _) hwargs); simpl; tauto]
        |solve [apply (proj1 (Forall_forall _ _) hwctor); simpl; tauto]].
  - rewrite !SpineModel.interp_apps,hr,hlift; cbn [map].
    rewrite SpineModel.interp_apps,hmk; exact he.
Qed.
End Expressions.
End SourceQuotSpines.
Print Assumptions SourceQuotSpines.reduction.
