(** Exact admission and extension for the actual theorem proposed
    after the seven-action history, including discarded subtrees. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations Inductive
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import Singleton ExecutableIota CallReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream LimitDecl LimitGate TwinStep BodyChecks
  NestedCore IotaRun SwitchKey DecisionChurch SyncTyping SyncSample SyncChoice.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require CrossBase.
From Joint Require Import SyncFilter SyncDetect.
From Joint Require GatesMask GatesMaskTyping GatesCount ArrowReader.
From Joint Require Import GateMinors.
Import GatesMask GatesMaskTyping.
From Joint Require Import GateBill GateEquality PureMoreTrace PrefixMatchRead PrefixMatch PrefixMatchAlias.
From Joint Require GatesTyping SwitchTyping.

Definition claim e := InputTheorem fresh [] truth e.
Definition insert e := entry theorem fresh [] truth e :: ds.

Lemma scope_of_read e : forall d v, read [] d e = Some v -> Syntax.scoped d e = true.
Proof.
  induction e; intros d v h;cbn [read] in h;cbn [Syntax.scoped];try discriminate;try reflexivity.
  - destruct (n <? d);[reflexivity|discriminate].
  - destruct (read [] d e1) eqn:x;[|discriminate].
    destruct (read [] d e2) eqn:y;[|discriminate]. now rewrite (IHe1 _ _ x),(IHe2 _ _ y).
  - destruct (read [] d e1) eqn:x;[|discriminate].
    destruct (read [] (S d) e2) eqn:y;[|discriminate]. now rewrite (IHe1 _ _ x),(IHe2 _ _ y).
  - destruct (read [] d e1) eqn:x;[|discriminate].
    destruct (read [] (S d) e2) eqn:y;[|discriminate]. now rewrite (IHe1 _ _ x),(IHe2 _ _ y).
Qed.

Lemma submit_value e f : Syntax.scoped 0 e = true ->
  admit (2+f) ds (claim e) =
    (_ <- check (2+f) ds [] empty_context e truth ;; Accept (insert e)).
Proof.
  intro ok. unfold claim,admit,checked_constant. rewrite ok. reflexivity.
Qed.

Theorem admission m s k j b l r f :
  let a := fork k j b l r in
  admit f ds (claim (program m s a)) =
    pay f (visit m s a) (insert (program m s a)).
Proof.
  intro a. destruct (GatesMask.reading m s a) as [X h].
  assert (lo : 9 <= fuel (visit m s a)) by exact (minimum m s k j b l r).
  destruct f as [|[|f]].
  - unfold pay. destruct (Nat.leb_spec (fuel (visit m s a)) 0);[lia|reflexivity].
  - unfold pay. destruct (Nat.leb_spec (fuel (visit m s a)) 1);[lia|reflexivity].
  - change (S (S f)) with (2+f).
    rewrite (submit_value f (scope_of_read h)).
    pose proof (type_check m s k j b l r (2+f)) as ck.
    change (check (2+f) ds [] empty_context (program m s a) truth = pay (2+f) (visit m s a) tt) in ck.
    rewrite ck. unfold pay. destruct (fuel (visit m s a) <=? 2+f), (pass (visit m s a));reflexivity.
Qed.

Section History.
Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E).

Lemma obligation m s a X : read [] 0 (program m s a) = Some X ->
  (pass (visit m s a) = true <-> VHasType E 0 [] X SwitchTyping.goal).
Proof.
  intro rx. rewrite correct.
  rewrite (@GatesTyping.tree tr E formed state 0 [] I [] 0 _ _ DecisionChurch.readable
      _ (GatesMask.ready m a s) X rx).
  symmetry. apply (aligned formed state).
Qed.

Theorem extension m s a X : read [] 0 (program m s a) = Some X ->
  pass (visit m s a) = true ->
  let out := insert (program m s a) in
  chunks out /\ exists d F, certified out (d::tr) F /\ rebuild out = Some F /\
    corresponds out F /\ SingletonBridge.sound F.
Proof.
  intros rx ok out. pose proof (proj1 (obligation rx) ok) as typing.
  set (v := semantic fresh 0 SwitchTyping.goal X).
  pose proof (VEnvDeclsWF_to_VEnvWF (history state)) as wf.
  pose proof (proj1 (proj2 (recover state))) as rel.
  assert (unused : find_decl fresh ds = None) by reflexivity.
  destruct (@entry_valid theorem E v wf typing (proj1 (all_names rel fresh) unused))
    as [F [step sched]].
  split;[apply constant_ok;exact formed|].
  exists (result_decl theorem v),F.
  assert (next : certified out (result_decl theorem v::tr) F).
  { constructor.
    - exact (entry_scan theorem fresh rx
        (eq_refl : read [] 0 truth = Some SwitchTyping.goal) (parsed state)).
    - exact (VEnvDeclsWF_decl step (history state)).
    - exact (scheduled_declaration wf (safe state) step sched). }
  exact (conj next (recover next)).
Qed.

Theorem bridge m s k j b l r f X :
  let a := fork k j b l r in
  read [] 0 (program m s a) = Some X ->
  ((exists out, admit f ds (claim (program m s a)) = Accept out) <->
    fuel (visit m s a) <= f /\ VExprWF E 0 [] X).
Proof.
  intros a rx. rewrite (well_typed formed state rx), <-correct.
  pose proof (admission m s k j b l r f) as adm.
  change (admit f ds (claim (program m s a)) = pay f (visit m s a) (insert (program m s a))) in adm.
  unfold pay in adm. destruct (Nat.leb_spec (fuel (visit m s a)) f), (pass (visit m s a)).
  - split;[auto|intro h;eexists;exact adm].
  - split;[intros [out h];rewrite adm in h;discriminate|intros [_ h];discriminate].
  - split;[intros [out h];rewrite adm in h;discriminate|intros [h _];lia].
  - split;[intros [out h];rewrite adm in h;discriminate|intros [h _];lia].
Qed.
End History.

Print Assumptions scope_of_read.
Print Assumptions submit_value.
Print Assumptions admission.
Print Assumptions obligation.
Print Assumptions extension.
Print Assumptions bridge.
