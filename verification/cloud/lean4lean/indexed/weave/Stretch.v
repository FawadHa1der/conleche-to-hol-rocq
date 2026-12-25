(** Any finite local beta prefix that exposes another occurrence of
    the formal argument. The next named call is opened in this round.
    Its residual operand can contain further occurrences. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower.
From Joint Require PolicyCore.
From Front Require Import HeadStep.
From Live Require Twins.
From Least Require Domain.
From Weave Require Iter Pending Prefix.
From Weave Require Import Witness.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition open_at x y:=core_apps (Domain.value b Iter.pass) [x;y].

Section Round.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context) (x:expr).
Local Abbreviation core f:=(whnf_core_step (checker_mode mode f env ps) f env ps false g).
Local Abbreviation go:=(step mode env ps g).
Local Abbreviation filled t:=(instantiate (body t) (call Twins.z x)).
Local Abbreviation found:=(find_decl Twins.z env=
  Some (entry exposed Twins.z [] (paint (arr b op)) (Domain.value b Iter.pass))).
Local Abbreviation reaches n t u:=(Prefix.trace n (body t) (body (Arrows.app (var 0) u))).

Lemma skip y f : core f (open_at x y)=PolicyCore.local mode f env ps g y.
Proof.
  exact (@PolicyCore.apply_batch mode env ps g NameAnon BDefault (paint b)
    (body Iter.pass) x [y] f).
Qed.

Lemma expose n t u f : reaches n t u ->
  core f (open_at x (filled t))=PolicyCore.local mode (f-n) env ps g
      (core_apps (EConst Twins.z []) [x;filled u]).
Proof.
  intro tr. rewrite skip. unfold call.
  rewrite (@Prefix.plug mode env ps g (EConst Twins.z []) x n _ _ tr f).
  reflexivity.
Qed.

Theorem next n t u f : found -> reaches n t u -> n+2<=f ->
  go f (open_at x (filled t))=Accept (WhnfContinue (open_at x (filled u))).
Proof.
  intros hit tr le.
  assert (run:core f (open_at x (filled t))=Accept (core_apps (EConst Twins.z []) [x;filled u])).
  { rewrite (@expose n t u f tr). replace (f-n) with (S (S (f-n-2))) by lia.
    exact (@Pending.rebuilt mode env ps g Twins.z Twins.z (paint (arr b op))
      HintOpaque (Domain.value b Iter.pass) (f-n-2) x [filled u] hit). }
  now rewrite (@Pending.finish mode env ps g Twins.z Twins.z (paint (arr b op))
    HintOpaque (Domain.value b Iter.pass) _ _ _ _ hit run).
Qed.

Theorem curve n t u f : found -> reaches n t u ->
  go f (open_at x (filled t))=
    if n+2<=?f then Accept (WhnfContinue (open_at x (filled u))) else Decline OutOfFuel.
Proof.
  intros hit tr. destruct (Nat.leb_spec (n+2) f) as [le|lt];[now apply (@next n)|].
  unfold step,whnf_round_step. rewrite (@expose n t u f tr).
  destruct (f-n) as [|[|k]] eqn:rem;[reflexivity|reflexivity|lia].
Qed.

Theorem last f : 1<=f -> go f (open_at x (body id))=Accept (WhnfDone (body id)).
Proof. destruct f;[lia|reflexivity]. Qed.
End Round.

Print Assumptions skip.
Print Assumptions expose.
Print Assumptions next.
Print Assumptions curve.
Print Assumptions last.
