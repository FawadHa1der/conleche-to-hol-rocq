(** Separate a mismatch during synthesis from a mismatch in later
    conversion. Test the old and resumed procedures on F x itself. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes EagerPolicy Declarations SemanticModel EnvDeclTheory.
From Joint Require Import Singleton SingletonBridge LimitGate CrossBase
  PrefixMatch PrefixMatchAlias PrefixMatchBridge PrefixMatchStream
  BodyChecks BodyConvertedChecks BodyCalc ZeroFuel ConvertSweep ConvertFamily
  Expose AutoGate BinderFuel BinderFuelBase BinderFuelPi BinderFuelResult
  LazyCompare LazyInfer LazyAdmit LazyBatch LazyThreshold LazyFamily
  ResumeCompare ResumeBatch ResumeDelay ResumeCost ResumeFamily ResumePrepare DomainPair DomainAdmit DomainPrepare DomainTree DomainTreeGrade DomainTreeAdmit DomainTreePrepare.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require Import NeutralDomain.
From Joint Require Import NeutralDomainCompare.
From Joint Require Import NeutralDomainAdmit.

From Joint Require Import DomainControls NeutralDomainPrepare.

Definition skipped k := Fork (Tip crossed) (Tip (wide k)).

Lemma tail_cost k : spine (skipped k) = 10 + k /\ fee (skipped k) = 9.
Proof. split;reflexivity. Qed.

Theorem header_masks k :
  quick (12 + k) (height crossed (skipped k)) = Decline OutOfFuel /\
  quick (13 + k) (height crossed (skipped k)) = Accept true /\
  check_header 8 env BodyChecks.fresh [alpha] (frame dst crossed (skipped k)) = Reject TypeMismatch /\
  admit 7 env (proposal crossed (skipped k)) = Decline OutOfFuel /\
  admit 8 env (proposal crossed (skipped k)) = Reject TypeMismatch.
Proof.
  rewrite !guard,(proj1 (tail_cost k)).
  replace (3 + (10 + k)) with (13 + k) by lia.
  rewrite Nat.leb_refl,(proj2 (Nat.leb_gt (13 + k) (12 + k)) ltac:(lia)).
  rewrite NeutralDomainAdmit.header,!NeutralDomainAdmit.crossed by reflexivity. repeat split.
Qed.

Theorem guard_returns k :
  check_header 5 env BodyChecks.fresh [alpha] (frame dst left (skipped k)) = Accept tt /\
  cmp 13 empty_context (frame src left (skipped k)) (frame dst left (skipped k)) = Accept false /\
  admit (12 + k) env (proposal left (skipped k)) = Decline OutOfFuel /\
  admit (13 + k) env (proposal left (skipped k)) = Reject TypeMismatch.
Proof.
  assert (p : need left (skipped k) = 13 + k).
  { change (Nat.max 5 (3 + Nat.max (10+k) 10) = 13 + k). lia. }
  rewrite NeutralDomainAdmit.header,comparison,!admission,p,Nat.leb_refl,
    (proj2 (Nat.leb_gt (13 + k) (12 + k)) ltac:(lia)).
  repeat split.
Qed.

Lemma later k b : need left (Tip (deep k b)) = 12 + k.
Proof.
  change (Nat.max 5 (3 + Nat.max 3 (S (S (charge (deep k b))))) = 12+k).
  rewrite deep_cost. lia.
Qed.

Theorem branch k :
  admit (11 + k) env (proposal left (Tip (deep k true))) = Decline OutOfFuel /\
  admit (12 + k) env (proposal left (Tip (deep k true))) =
    Accept (updated left (Tip (deep k true))) /\
  admit (12 + k) env (proposal left (Tip (deep k false))) = Reject TypeMismatch.
Proof.
  rewrite !admission,!later,Nat.leb_refl,(proj2 (Nat.leb_gt (12 + k) (11 + k)) ltac:(lia)).
  repeat split.
Qed.

Section Old.
Variables (s n:nat).
Let old := calc LazyCompare.route (S s) n env [alpha].

Lemma old_misses a : easy (path a) (layers a) (good a) = false ->
  old (ctx (dst a) a) atom = None.
Proof.
  intro hard.
  assert (u : lift 1 0 (family a) = family a).
  { apply closed_lift. unfold family,node. cbn [scoped].
    rewrite (@side_scope src (or_introl eq_refl)). reflexivity. }
  assert (v : lift 2 0 (dst a) = dst a) by (apply closed_lift,scope).
  unfold old,atom. cbn [calc].
  change (BodyCalc.grade _ _ _ _ (EBVar 0)) with (Some (lift 1 0 (family a))).
  change (BodyCalc.grade _ _ _ _ (EBVar 1)) with (Some (lift 2 0 (dst a))).
  rewrite u,v,see_function. unfold family,node.
  change (argument _ _ _ _ _ _ _ _) with (LazyThreshold.probe (S n) (ctx (dst a) a) (src a) (dst a)).
  unfold src,dst. rewrite prior_fails by exact hard. now rewrite andb_false_r.
Qed.

Lemma lose g A B : old (push_binding g A None) B = None -> old g (node A B) = None.
Proof.
  unfold old,node. intro h. cbn [calc]. rewrite h.
  destruct (view _ _ _ _ g _) as [[]|];reflexivity.
Qed.

Theorem old_header a t : easy (path a) (layers a) (good a) = false ->
  LazyAdmit.header LazyCompare.route (S s) n env [alpha] (frame dst a t) = None.
Proof.
  intro hard. unfold LazyAdmit.header.
  assert (p : old empty_context (frame dst a t) = None).
  { apply lose,lose.
    change (old (ctx (dst a) a) (node atom (allP dst t)) = None).
    unfold node,old. cbn [calc]. pose proof (old_misses hard) as h. unfold old in h.
    rewrite h. reflexivity. }
  unfold old in p. rewrite p. reflexivity.
Qed.

Theorem strict a t : easy (path a) (layers a) (good a) = false ->
  good a = true -> agrees t = true -> S (charge a) <= S (S n) ->
  LazyAdmit.header LazyCompare.route (S s) n env [alpha] (frame dst a t) = None /\
  LazyAdmit.header ResumeCompare.route (S s) n env [alpha] (frame dst a t) =
    Some (ESort (height a t)).
Proof. intros hard ok yes le. split;[apply old_header|apply signature];assumption. Qed.
End Old.

Print Assumptions tail_cost.
Print Assumptions header_masks.
Print Assumptions guard_returns.
Print Assumptions later.
Print Assumptions branch.
Print Assumptions old_misses.
Print Assumptions lose.
Print Assumptions old_header.
Print Assumptions strict.
