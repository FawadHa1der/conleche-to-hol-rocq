(** A trace can be lifted from the ordinary decision tree with the same
    cost. The public and repaired syntax are tracked separately. *)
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
From Joint Require Import Gates.

Section Trace.
Variables (ps:list name) (g:Syntax.context) (p:nat -> expr).
Inductive log : forest -> nat -> expr -> expr -> Prop :=
| base a n y : (forall f, whnf f ds ps g (code p a) = timed n f y) ->
    log (terminal a) n y y
| blocked i t l r u m : clock p t u m -> answer u = None ->
    log (decide i t l r) (2+m) (write p (decide i t l r)) (write p (decide i u l r))
| selected i t l r u b m n y z : clock p t u m -> answer u = Some b ->
    log (side b l r) n y z -> log (decide i t l r) (2+Nat.max m n) y z.
End Trace.

Lemma lift ps g p a : forall n Y Z, trace ps g p (erase a) n Y Z ->
  exists y z, log ps g p a n y z.
Proof.
  induction a as [a|i t l ih r jh];intros n Y Z run;cbn [erase] in run.
  - inversion run;subst. do 2 eexists. now constructor.
  - inversion run as [|? ? ? u m ck miss|? ? ? u b m k y z ck hit sub];subst.
    + do 2 eexists. exact (@blocked ps g p i t l r u m ck miss).
    + assert (branch : exists x w, log ps g p (side b l r) k x w)
        by (destruct b;[eapply ih|eapply jh];exact sub).
      destruct branch as [x [w inside]]. exists x,w. exact (@selected ps g p i t l r u b m k x w ck hit inside).
Qed.

Section Replay.
Context {ps:list name} {g:Syntax.context} {d:nat} {p:nat -> expr} {q:nat -> VExpr}
  (loc:slots g d) (rd:reads ps d p q).

Lemma build a : ready ps d a -> terminates (erase a) -> exists n y z, log ps g p a n y z.
Proof.
  intros ok done. destruct (DecisionTrace.build loc rd done (erase_valid ok)) as (n & Y & Z & t).
  exists n. exact (lift t).
Qed.

Theorem exact_cost a n y z : log ps g p a n y z -> ready ps d a ->
  forall f, whnf f ds ps g (write p a) = timed n f y.
Proof.
  induction 1 as [a n y leaf|i t l r u m ck tag|i t l r u b m n y z ck tag _ ih];
    intros ok f;[exact (leaf f)| |];rewrite (Gates.public loc rd ok);
    destruct f as [|[|k]];try reflexivity;cbn [write];rewrite (Gates.step ck),tag.
  - unfold timed. change (2+m <=? S (S k)) with (m <=? k).
    destruct (m <=? k);reflexivity.
  - destruct ok as [_ [_ [x w]]].
    assert (good : ready ps d (side b l r)) by (destruct b;assumption).
    specialize (ih good k). rewrite (Gates.public loc rd good) in ih.
    replace (side b (write p l) (write p r)) with (write p (side b l r))
      by (destruct b;reflexivity).
    rewrite ih. unfold timed. change (2+Nat.max m n <=? S (S k)) with (Nat.max m n <=? k).
    destruct (Nat.leb_spec m k),(Nat.leb_spec n k),(Nat.leb_spec (Nat.max m n) k);try lia;reflexivity.
Qed.

Lemma necessary a f y : ready ps d a -> whnf f ds ps g (write p a) = Accept y ->
  terminates (erase a).
Proof.
  intros ok run. rewrite (Gates.public loc rd ok) in run.
  destruct (Gates.sound loc rd ok f) as [bad|(z & h & _ & term)];[congruence|exact term].
Qed.

Theorem value a f y : ready ps d a ->
  (whnf f ds ps g (write p a) = Accept y <->
    exists n z, log ps g p a n y z /\ n <= f).
Proof.
  intro ok. split.
  - intro run. destruct (build ok (necessary ok run)) as (n & v & z & t).
    rewrite (exact_cost t ok) in run. unfold timed in run.
    destruct (Nat.leb_spec n f);[|discriminate]. injection run as ->. now exists n,z.
  - intros (n & z & t & le). rewrite (exact_cost t ok).
    unfold timed. now rewrite (proj2 (Nat.leb_le n f) le).
Qed.

Theorem halts a : ready ps d a ->
  ((exists f y, whnf f ds ps g (write p a) = Accept y) <-> terminates (erase a)).
Proof.
  intro ok. split.
  - intros [f [y run]]. exact (necessary ok run).
  - intro endpt. destruct (build ok endpt) as (n & y & z & t).
    exists n,y. apply (proj2 (value n y ok)). exists n,z. auto.
Qed.

Theorem threshold a f : ready ps d a ->
  (whnf f ds ps g (write p a) = Decline OutOfFuel <->
   whnf f ds ps g (compile p (erase a)) = Decline OutOfFuel).
Proof.
  intro ok. pose proof (erase_valid ok) as valid.
  assert (test : terminates (erase a) ->
    (whnf f ds ps g (write p a) = Decline OutOfFuel <->
     whnf f ds ps g (compile p (erase a)) = Decline OutOfFuel)).
  { intro term. destruct (DecisionTrace.build loc rd term valid) as (n & Y & Z & run).
    destruct (lift run) as (y & z & t).
    rewrite (exact_cost t ok),(DecisionTrace.exact_cost loc rd run valid).
    unfold timed. destruct (n <=? f);split;congruence. }
  rewrite (Gates.public loc rd ok),(DecisionTree.public loc rd valid) in test |- *.
  destruct (Gates.sound loc rd ok f) as [bad|(z & h & _ & term)];[|now apply test].
  destruct (DecisionTree.sound loc rd valid f) as [bad'|(z & h & _ & term)];[now split|now apply test].
Qed.
End Replay.

Print Assumptions lift.
Print Assumptions build.
Print Assumptions exact_cost.
Print Assumptions necessary.
Print Assumptions value.
Print Assumptions halts.
Print Assumptions threshold.
