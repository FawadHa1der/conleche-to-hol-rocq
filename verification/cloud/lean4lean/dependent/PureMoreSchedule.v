(* SPDX-License-Identifier: Apache-2.0
   Reorder a declaration block by dependencies. A constant and its
   defining equation can be processed together even if the original
   declaration installs all constants first. Remaining equations can be
   discharged at any point where they have become derivable.

   We reason about membership, not equality of VEnv records. No choice of
   enumeration order for lookup functions or predicates is required. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import PullTrace PureMoreTransport.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Record Adds (E F : VEnv) (cs : list VConstVal) (ds : list VDefEq) : Prop := {
  added_constants : forall c,
    venv_constants F (vcv_name c) = Some (vcv_const c) <->
      In c cs \/ venv_constants E (vcv_name c) = Some (vcv_const c);
  added_rules : forall d,
    venv_defeqs F d <-> In d ds \/ venv_defeqs E d
}.

Lemma adds_nil E : Adds E E [] [].
Proof. split; intros; simpl; tauto. Qed.

Lemma adds_const E F c :
  venv_add_const E (vcv_name c) (vcv_const c) = Some F -> Adds E F [c] [].
Proof.
  intro add. constructor.
  - intro k. split.
    + intro h. rewrite (venv_add_const_constants_eq _ add) in h.
      destruct (name_eqb (vcv_name k) (vcv_name c)) eqn:e.
      * left. left. apply name_eqb_eq in e.
        destruct c, k. simpl in *. congruence.
      * now right.
    + intros [[<- | []] | h].
      * exact (venv_add_const_lookup_self _ _ _ add).
      * exact (venv_ord_const (venv_add_const_ordered _ _ _ add) h).
  - unfold venv_add_const in add. destruct (venv_constants E (vcv_name c));
      [discriminate|]. inversion add; subst. simpl; tauto.
Qed.

Lemma adds_rules E ds : Adds E (venv_add_raw_defeqs E ds) [] ds.
Proof.
  constructor.
  - intro c. rewrite raw_constants. simpl. tauto.
  - apply raw_equations_spec.
Qed.

Lemma adds_trans E M F cs ds cs' ds' :
  Adds E M cs ds -> Adds M F cs' ds' ->
  Adds E F (cs ++ cs') (ds ++ ds').
Proof.
  intros [c d] [c' d']. constructor.
  - intro x. rewrite c', c, in_app_iff. tauto.
  - intro x. rewrite d', d, in_app_iff. tauto.
Qed.

Lemma adds_constants E F cs :
  venv_add_const_vals E cs = Some F -> Adds E F cs [].
Proof.
  revert E. induction cs as [|c cs ih]; intros E add; simpl in add.
  - inversion add. apply adds_nil.
  - destruct (venv_add_const E (vcv_name c) (vcv_const c)) as [M|] eqn:h;
      [|discriminate].
    exact (adds_trans (adds_const h) (ih M add)).
Qed.

Lemma adds_order E F H cs ds :
  Adds E F cs ds -> Adds E H cs ds -> venv_ordered F H.
Proof.
  intros [cf df] [ch dh]. constructor.
  - intros n ci h.
    exact (proj2 (ch {|vcv_name:=n;vcv_const:=ci|})
      (proj1 (cf {|vcv_name:=n;vcv_const:=ci|}) h)).
  - intros d h. exact (proj2 (dh d) (proj1 (df d) h)).
Qed.

Lemma adds_theory E F H cs ds :
  Adds E F cs ds -> Adds E H cs ds -> SameTheory F H.
Proof.
  intros f h. split; intros U G x y T eq.
  - exact (VEnvOrdered_preserve_VIsDefEq (adds_order f h) eq).
  - exact (VEnvOrdered_preserve_VIsDefEq (adds_order h f) eq).
Qed.

Inductive Schedule : VEnv -> list VConstVal -> list VDefEq -> Prop :=
| schedule_done E : Schedule E [] []
| schedule_const E M c cs ds :
    VConstantWF E (vcv_const c) ->
    venv_add_const E (vcv_name c) (vcv_const c) = Some M ->
    Schedule M cs ds ->
    Schedule E (c :: cs) ds
| schedule_delta E M dv cs ds :
    VDefValWF E dv ->
    venv_add_const E (vdv_name dv) (vdv_to_constant dv) = Some M ->
    Schedule (venv_add_defeq M (vdef_to_defeq dv)) cs ds ->
    Schedule E (vdv_const dv :: cs) (vdef_to_defeq dv :: ds)
| schedule_proved E d cs ds :
    Derivable E d ->
    Schedule (venv_add_defeq E d) cs ds ->
    Schedule E cs (d :: ds)
| schedule_reorder E cs ds cs' ds' :
    (forall c, In c cs <-> In c cs') ->
    (forall d, In d ds <-> In d ds') ->
    Schedule E cs ds -> Schedule E cs' ds'.

Theorem schedule_sound E cs ds :
  Schedule E cs ds -> VEnvWF E -> DefEqInjectivity E ->
  exists F, VEnvWF F /\ DefEqInjectivity F /\ Adds E F cs ds.
Proof.
  induction 1 as [E |E M c cs ds ty add rest ih
    |E M dv cs ds val add rest ih |E d cs ds known rest ih
    |E cs ds cs' ds' sameC sameD old ih]; intros wf inj.
  - exists E. split; [assumption|]. split; [assumption|apply adds_nil].
  - destruct (ih (@VEnvWF_add_const E (vcv_name c) (vcv_const c) M wf ty add)
      (@DefEqInjectivity_add_const _ _ _ _ wf inj ty add))
      as (F & good & inv & after).
    exists F. split; [assumption|]. split; [assumption|].
    exact (adds_trans (adds_const add) after).
  - pose proof (@VDeclWF_def E M dv val add) as step.
    destruct (ih (proj1 (VDeclWF_wf wf step))
      (DefEqInjectivity_add_def wf inj val add))
      as (F & good & inv & after).
    exists F. split; [assumption|]. split; [assumption|].
    exact (adds_trans (@adds_const E M (vdv_const dv) add)
      (adds_trans (adds_rules M [vdef_to_defeq dv]) after)).
  - assert (one : forall j, In j [d] -> Derivable E j).
    { intros j [<-|[]]. exact known. }
    destruct (ih (VEnvWF_add_defeq wf (derivable_wf wf known))
      (proj1 (@injectivity_rules E [d] wf one) inj))
      as (F & good & inv & after).
    exists F. split; [assumption|]. split; [assumption|].
    exact (adds_trans (adds_rules E [d]) after).
  - destruct (ih wf inj) as (F & good & inv & [c d]).
    exists F. split; [assumption|]. split; [assumption|]. constructor.
    + intro x. rewrite <- sameC. apply c.
    + intro x. rewrite <- sameD. apply d.
Qed.

Theorem scheduled_extension E F cs ds :
  VEnvWF E -> VEnvWF F -> Adds E F cs ds ->
  Schedule E cs ds -> DefEqInjectivity E -> DefEqInjectivity F.
Proof.
  intros we wf target plan inj.
  destruct (schedule_sound plan we inj) as (H & wh & ih & build).
  exact (same_theory_preserves wh wf (adds_theory build target) ih).
Qed.

Lemma schedule_rules E ds :
  (forall d, In d ds -> Derivable E d) -> Schedule E [] ds.
Proof.
  revert E. induction ds as [|d ds ih]; intros E known; [constructor|].
  apply schedule_proved; [exact (known d (or_introl eq_refl))|].
  apply ih. intros j h. exact (VEnvOrdered_preserve_VIsDefEq
    (venv_add_defeq_ordered E d) (known j (or_intror h))).
Qed.

Lemma schedule_constants E M cs cs' ds :
  (forall c, In c cs -> VConstantWF E (vcv_const c)) ->
  venv_add_const_vals E cs = Some M ->
  Schedule M cs' ds ->
  Schedule E (cs ++ cs') ds.
Proof.
  revert E. induction cs as [|c cs ih]; intros E good add rest; simpl in add.
  - inversion add; subst. exact rest.
  - destruct (venv_add_const E (vcv_name c) (vcv_const c)) as [H|] eqn:a;
      [|discriminate].
    apply schedule_const with (M:=H); [exact (good c (or_introl eq_refl))|exact a|].
    apply (ih H); [|exact add|exact rest].
    intros k hk. exact (VConstantWF_mono (venv_add_const_ordered _ _ _ a)
      (good k (or_intror hk))).
Qed.

Print Assumptions adds_theory.
Print Assumptions schedule_sound.
Print Assumptions scheduled_extension.
Print Assumptions schedule_rules.
Print Assumptions schedule_constants.
