(** Public raw observation with no user-supplied dictionary, arrow
    domain or call indices. Targets are the actual LeanPort names. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy SemanticModel.
From Joint Require Import Arrows Universal WeakHead LabelledProgram ArrowReader ArrowMachine
  BottomView PrefixMatchAlias SeedTower ComposeData PickTable NeutralRead NeutralCost.
From Joint Require Reduction NeutralRaw NeutralScott NeutralProbe MixedFast.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Fixpoint wrap (names:list name) x :=
  match names with
  | []=>x
  | n::ns=>EApp (EConst n []) (wrap ns x)
  end.

Lemma spell ns w x : wrap (map (at_name ns) w) x=calls ns w x.
Proof. induction w;[reflexivity|]. cbn [map wrap calls]. now rewrite IHw. Qed.

Section Test.
Variables (env:environment) (rs:list input_decl) (targets:list name)
  (f:nat) (out:environment).

Definition run :=
  match MixedFast.run env rs targets f with
  | None=>None
  | Some (p,a,w,_)=>NeutralProbe.run f p a env rs w
  end.
Definition admitted :=
  (exists p a,MixedFast.form p a env rs targets) /\
  check_declarations f env rs=Accept out.

Lemma link p a w ds :
  MixedFast.run env rs targets f=Some (p,a,w,ds) ->
  NeutralProbe.domain f p a env rs w ds /\
  map (at_name (NeutralRaw.names p rs)) w=targets.
Proof.
  intro hit. destruct (MixedFast.sound hit) as [[form _] yes].
  apply MixedFast.selected in hit as (_ & _ & _ & read).
  apply MixedFast.decode in read. unfold NeutralProbe.domain. tauto.
Qed.

Lemma forward b : run=Some (out,b) ->
  exists p a w,MixedFast.run env rs targets f=Some (p,a,w,out) /\
               NeutralProbe.run f p a env rs w=Some (out,b).
Proof.
  unfold run. destruct (MixedFast.run _ _ _ _) as [[[[p a] w] ds]|] eqn:hit;[|discriminate].
  intro ok. pose proof (proj1 (@NeutralProbe.total f p a env rs w out)
    (ex_intro _ b ok)) as [_ [yes _]].
  destruct (MixedFast.sound hit) as [_ accepted]. rewrite accepted in yes.
  injection yes as ->. now exists p,a,w.
Qed.

Theorem total : (exists b,run=Some (out,b)) <-> admitted.
Proof.
  unfold admitted. rewrite <-MixedFast.exact. split.
  - intros [b ok]. destruct (forward ok) as (p & a & w & hit & _). now exists p,a,w.
  - intros (p & a & w & hit). unfold run. rewrite hit. apply NeutralProbe.total.
    exact (proj1 (link hit)).
Qed.

Variable colour:tm unit -> tm Arrows.tree.
Hypothesis erase:forall t,forget (colour t)=t.

Definition succeeds t :=
  exists k y,whnf k out [] empty_context (wrap targets (body (colour t)))=Accept y.
Definition reflects := forall t,Arrows.scoped 0 t -> (succeeds t <-> wh_halts t).
Definition separates := succeeds Reduction.identity /\ ~succeeds Reduction.omega.

Theorem specification b : run=Some (out,b) ->
  (b=true <-> reflects) /\ (b=true <-> separates).
Proof.
  intro ok. destruct (forward ok) as (p & a & w & hit & test).
  destruct (NeutralProbe.specification test erase) as [one [two _]].
  pose proof (proj2 (link hit)) as names.
  assert (eq:forall t,succeeds t <-> NeutralScott.succeeds (NeutralRaw.names p rs) out w colour t).
  { intro t. unfold succeeds,NeutralScott.succeeds. now rewrite <-names,spell. }
  split.
  - rewrite one. unfold reflects,NeutralScott.reflects.
    split;intros all t sc;[rewrite eq|rewrite <-eq];apply all;assumption.
  - unfold separates. rewrite !eq. exact two.
Qed.

Theorem exact b :
  run=Some (out,b) <-> admitted /\ (b=true <-> reflects).
Proof.
  split.
  - intro ok. split;[apply total;now exists b|exact (proj1 (specification ok))].
  - intros [valid iff]. destruct (proj2 total valid) as [c ok].
    pose proof (proj1 (specification ok)) as other.
    assert (b=c) by (destruct b,c;intuition discriminate). now subst b.
Qed.
End Test.

Print Assumptions spell.
Print Assumptions link.
Print Assumptions forward.
Print Assumptions total.
Print Assumptions specification.
Print Assumptions exact.

From Joint Require Import AutoPriorTests.
From Joint Require NeutralCases.
Example named :
  run [] NeutralCases.reqs [q] 32=Some (NeutralCases.out,true) /\
  run [] NeutralCases.reqs [z;r] 32=Some (NeutralCases.out,false) /\
  run [] NeutralCases.reqs [index 999] 32=None /\
  run NeutralCases.out [] [z;r] 0=Some (NeutralCases.out,false) /\
  run NeutralCases.out [] [q] 0=Some (NeutralCases.out,true).
Proof. vm_compute. repeat split. Qed.
Print Assumptions named.
