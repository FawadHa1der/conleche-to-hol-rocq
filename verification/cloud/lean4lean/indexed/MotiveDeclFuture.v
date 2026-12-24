(** Future declarations are prepended, in newest-first order.
    A future must be independently readable so that its final inductive
    block cannot straddle the proposed boundary. No typing, freshness
    or certification hypothesis is required for reading the future. *)
From Stdlib Require Import List Arith Bool.
From LeanPort Require Import Syntax Checker Declarations SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import CallReader PrefixMatchReplay PrefixMatchRead PrefixMatch
  PrefixMatchBridge PrefixMatchAlias PrefixMatchStream PureMoreTrace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import LimitGate BodyChecks Motive MotiveDecl MotiveDeclExact
  MotiveDeclHistory MotiveDeclOpaque.

Lemma scan_append : forall p t, scan p = Some t ->
  forall a, scan (p ++ a) = option_map (app t) (scan a).
Proof.
  fix ih 1. intros [|f xs] tr h a.
  - injection h as <-. cbn [app]. destruct (scan a);reflexivity.
  - cbn [scan app] in h |- *. destruct (width f) in h |- *.
    + destruct (read_plain f) as [d|] eqn:rd; [|discriminate].
      destruct (scan xs) as [ts|] eqn:tail; [|discriminate].
      injection h as <-. rewrite (ih xs ts tail a). now destruct (scan a).
    + destruct xs as [|c [|b rest]];try discriminate. cbn [app].
      destruct (SingletonStep.project_block [f;c;b]) as [d|] eqn:rd; [|discriminate].
      destruct (scan rest) as [ts|] eqn:tail; [|discriminate].
      injection h as <-. rewrite (ih rest ts tail a). now destruct (scan a).
    + destruct xs as [|l [|r [|b rest]]];try discriminate. cbn [app].
      destruct (LimitProject.project [f;l;r;b]) as [d|] eqn:rd; [|discriminate].
      destruct (scan rest) as [ts|] eqn:tail; [|discriminate].
      injection h as <-. rewrite (ih rest ts tail a). now destruct (scan a).
Qed.

Lemma replay_append t a b : replay a = replay b -> replay (t ++ a) = replay (t ++ b).
Proof.
  intro eq. induction t as [|d t ih];[exact eq|]. cbn [app replay]. now rewrite ih.
Qed.

Theorem observers p t a b :
  scan p = Some t -> rebuild a = rebuild b -> rules a = rules b ->
  rebuild (p ++ a) = rebuild (p ++ b) /\ rules (p ++ a) = rules (p ++ b).
Proof.
  intros ok. unfold rebuild,rules. rewrite ! (scan_append ok).
  destruct (scan a) as [x|], (scan b) as [y|];cbn [option_map];
    intros r e;try discriminate;[|auto].
  split;[exact (replay_append t r)|]. injection e as eq.
  now rewrite !flat_map_app,eq.
Qed.

Lemma suffix t a F : VEnvDeclsWF (t ++ a) F -> exists E, VEnvDeclsWF a E.
Proof.
  revert F. induction t as [|x t ih];intros F full.
  - now exists F.
  - inversion full;subst. eapply ih;eassumption.
Qed.

Lemma replace_tail t a b F :
  VEnvDeclsWF (t ++ a) F -> replay a = replay b ->
  (VEnvDeclsWF (t ++ b) F <-> exists E, VEnvDeclsWF b E).
Proof.
  intros full eq. split;[intro h;exact (suffix h)|].
  intros [E good]. revert F full. induction t as [|d t ih];intros F full.
  - cbn [app] in full. rewrite (reconstruct full),(reconstruct good) in eq.
    injection eq as ->. exact good.
  - inversion full as [|A B x tr step old];subst.
    exact (VEnvDeclsWF_decl step (ih _ old)).
Qed.

Theorem no_repair p t a : scan p = Some t ->
  realizable (p ++ a) -> realizable a.
Proof.
  intros ok (tr & F & input & hist). rewrite (scan_append ok) in input.
  destruct (scan a) as [u|] eqn:ra;[|discriminate]. injection input as <-.
  destruct (suffix hist) as [E old]. now exists u,E.
Qed.

(** The certificate at F supplies the final injectivity proof. For the
    replacement it suffices to have a well-formed older history reaching
    the same intermediate semantic environment. *)
Theorem transport p t a b tr F : scan p = Some t -> rebuild a = rebuild b ->
  certified (p ++ a) tr F -> realizable b -> exists ts, certified (p ++ b) ts F.
Proof.
  intros ok eq [input hist inj] (u & E & out & old).
  rewrite (scan_append ok) in input. unfold rebuild in eq. rewrite out in eq.
  destruct (scan a) as [v|];[|discriminate]. injection input as <-.
  exists (t ++ u). constructor.
  - now rewrite (scan_append ok),out.
  - exact (proj2 (replace_tail hist eq) (ex_intro _ E old)).
  - exact inj.
Qed.

Definition after p k c j b d := p ++ candidate opaque k c j b d.

Theorem indistinguishable p t d k c j b k' c' j' b' :
  scan p = Some t ->
  let a := after p k c j b d in let z := after p k' c' j' b' d in
  map signature a = map signature z /\ rebuild a = rebuild z /\ rules a = rules z.
Proof.
  intros ok a z. split.
  - unfold a,z,after. now rewrite !map_app.
  - destruct (same d k c j b k' c' j' b') as [r e].
    exact (observers ok r e).
Qed.

(** For fixed statement d, compare with a matching opaque body.
    All later declarations are kept byte for byte. *)
Theorem classify p t k c j b d :
  scan p = Some t ->
  (certifiable (after p k c j b d) <->
    (c = b /\ c = d) /\ certifiable (after p 0 d 0 d d)).
Proof.
  intro ok. pose proof (proj1 (same d k c j b 0 d 0 d)) as eq.
  split.
  - intros (tr & F & full). split.
    + apply (proj1 (good_history opaque k c j b d ltac:(discriminate))).
      apply (no_repair ok),realize. now exists tr,F.
    + assert (real : realizable (candidate opaque 0 d 0 d d)).
      { apply (proj2 (good_history opaque 0 d 0 d d ltac:(discriminate))). auto. }
      destruct (transport ok eq full real) as [ts next]. now exists ts,F.
  - intros [aligned (tr & F & full)].
    pose proof (proj2 (good_history opaque k c j b d ltac:(discriminate)) aligned) as real.
    destruct (transport ok (eq_sym eq) full real) as [ts next]. now exists ts,F.
Qed.

Theorem persists p t k j d :
  scan p = Some t ->
  let a := after p k d j d d in let z := after p k (negb d) j d d in
  certifiable a ->
  ~ realizable z /\ exists F, VEnvWF F /\ SingletonBridge.sound F /\
    rebuild a = Some F /\ rebuild z = Some F /\ corresponds a F /\ corresponds z F.
Proof.
  intros ok a z [tr [F cert]]. split.
  - intro bad.
    destruct (mismatch k j d) as (_ & _ & _ & _ & _ & no & _).
    exact (no (no_repair ok bad)).
  - destruct (recover cert) as [r [corr sound]].
    assert (other : rebuild z = Some F).
    { unfold z. rewrite <-(proj1 (proj2 (indistinguishable d k d j d k (negb d) j d ok))).
      exact r. }
    exists F. exact (conj (VEnvDeclsWF_to_VEnvWF (history cert)) (conj sound
      (conj r (conj other (conj corr (rebuild_exact other)))))).
Qed.

Print Assumptions scan_append.
Print Assumptions replay_append.
Print Assumptions observers.
Print Assumptions suffix.
Print Assumptions replace_tail.
Print Assumptions no_repair.
Print Assumptions transport.
Print Assumptions indistinguishable.
Print Assumptions classify.
Print Assumptions persists.
