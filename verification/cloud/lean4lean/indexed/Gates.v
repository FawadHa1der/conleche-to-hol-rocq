(** Executable index expressions at every node. Halting tests do not
    inspect these expressions. Public misses retain the original node. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory Inductive InjectivityPreservation.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream GenericRank LimitDecl LimitHistory LimitDependent
  LimitGate LimitTelescope TwinTyped TwinHead TwinStep TwinCore BodyChecks
  Arrows WeakHead LabelledProgram ReadSubBeta JointPatterns JointNormal JointRest
  SwitchKey SwitchTree SwitchImage SwitchTyping DecisionPaint DecisionCost
  DecisionTree DecisionActive DecisionTrace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import NestedCore JointRoute DecisionTyping DecisionIndex.
From Joint Require Import SyncTyping.
From Joint Require Import JointPublic.
From Joint Require Reopen DecisionCanonical DecisionRigid.

Inductive forest :=
| terminal (a:menu)
| decide (i:expr) (t:tm Arrows.tree) (l r:forest).

Fixpoint write p a :=
  match a with
  | terminal m => code p m
  | decide i t l r => gate i (test p t) (write p l) (write p r)
  end.
Fixpoint erase a :=
  match a with
  | terminal m => bundle m
  | decide _ t l r => ask t (erase l) (erase r)
  end.
Fixpoint ready ps d a : Prop :=
  match a with
  | terminal m => well d m
  | decide i t l r => (exists D, read ps d i = Some D) /\
      Arrows.scoped 2 t /\ ready ps d l /\ ready ps d r
  end.

Lemma erase_valid ps d a : ready ps d a -> valid d (erase a).
Proof. induction a;cbn;intuition. Qed.

Lemma readable ps d p q a : reads ps d p q -> ready ps d a ->
  exists X, read ps d (write p a) = Some X.
Proof.
  intro rd. induction a as [m|i t l ih r jh];intro ok;[exact (SwitchTree.readable rd ok)|].
  destruct ok as [[D ri] [_ [x y]]]. destruct (ih x) as [L rl],(jh y) as [R rr].
  destruct (@paint_read ps t 0 d p q rd (Nat.le_0_l d)) as [T rt].
  eexists. exact (SyncTyping.reading (t:=test p t) ri rt rl rr).
Qed.

Lemma erase_side b l r : erase (side b l r) = side b (erase l) (erase r).
Proof. destruct b;reflexivity. Qed.

Lemma step p t u m : clock p t u m -> forall ps g k i l r,
  core (S (S k)) ds ps g (gate i (test p t) l r) =
  if m <=? k then
    match answer u with
    | Some b => core k ds ps g (side b l r)
    | None => Accept (gate i (test p t) l r)
    end else Decline OutOfFuel.
Proof.
  intros [_ work] ps g k i l r.
  etransitivity;[exact (@TwinCore.run ds ps g twin one eq_refl select l r i (test p t) [] k)|].
  specialize (work ps g k). unfold timed in work. destruct (m <=? k).
  - rewrite (exposed work). cbn [Syntax.bind]. rewrite DecisionCost.action. destruct (answer u) as [b|];[|reflexivity].
    exact (@TwinCore.arm ds ps g one select l r i (test p t) [] k b).
  - unfold core_to_constructor. rewrite work. reflexivity.
Qed.

Section Run.
Context {ps:list name} {g:Syntax.context} {d:nat} {p:nat -> expr} {q:nat -> VExpr}
  (loc:slots g d) (rd:reads ps d p q).

Theorem sound a : ready ps d a -> forall f,
  core f ds ps g (write p a) = Decline OutOfFuel \/
  exists y, core f ds ps g (write p a) = Accept y /\ inert y /\ terminates (erase a).
Proof.
  induction a as [a|i t l ih r jh];intros ok f.
  - exact (DecisionTree.sound loc rd (erase_valid ok) f).
  - destruct ok as [_ [_ [x y]]]. destruct f as [|[|k]];try (left;reflexivity).
    cbn [write]. destruct (DecisionCost.demand p t ps g k) as [bad|[u path]].
    + left. etransitivity;[exact (@TwinCore.run ds ps g twin one eq_refl select
        (write p l) (write p r) i (test p t) [] k)|].
      unfold core_to_constructor. rewrite bad. reflexivity.
    + destruct (DecisionCost.cost p path) as [m work]. rewrite (step (conj path work)).
      destruct (m <=? k);[|now left]. destruct (answer u) as [b|] eqn:choice.
      * assert (cont : core k ds ps g (write p (side b l r)) = Decline OutOfFuel \/
          exists z, core k ds ps g (write p (side b l r)) = Accept z /\ inert z /\
            terminates (erase (side b l r))) by (destruct b;[apply ih|apply jh];assumption).
        replace (side b (write p l) (write p r)) with (write p (side b l r))
          by (destruct b;reflexivity).
        destruct cont as [bad|(z & h & safe & term)];[now left|].
        rewrite erase_side in term. right. exists z. exact (conj h (conj safe
          (@hit t (erase l) (erase r) u b path choice term))).
      * right. eexists. split;[reflexivity|]. split;[split;reflexivity|].
        exact (@miss t (erase l) (erase r) u path choice).
Qed.

Theorem public a : ready ps d a -> forall f,
  whnf f ds ps g (write p a) = core f ds ps g (write p a).
Proof.
  intros ok [|k];[reflexivity|]. destruct (readable rd ok) as [X rx].
  unfold whnf. rewrite (read_supported rx ds). apply DecisionCost.finish.
  destruct (sound ok (S k)) as [bad|(y & run & safe & _)];[now left|right;eauto].
Qed.
End Run.

Print Assumptions erase_valid.
Print Assumptions readable.
Print Assumptions erase_side.
Print Assumptions step.
Print Assumptions sound.
Print Assumptions public.
