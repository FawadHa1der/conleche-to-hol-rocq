(** No first admission can divide the 64 possible six-bit bodies
    evenly. Either a whole half and one additional word are cheap,
    or a whole half and one additional word must time out. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations Inductive
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import Singleton ExecutableIota CallReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream LimitDecl LimitGate TwinStep BodyChecks
  NestedCore IotaRun SwitchKey DecisionChurch SyncTyping SyncSample SyncChoice.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require CrossBase ArrowReader DecisionCost.
From Joint Require Import SyncFilter SyncDetect ShapeBase.

From Joint Require ShapeSub ShapeLevel ShapeCompare ShapeFrontSort ShapeFrontExpect ShapeDecl.
From Joint Require ShapeTarget ShapePre.
From Joint Require Import ShapeAlphaBase ShapeInfer.
From Joint Require ShapeRaw ShapeSubmit.
From Joint Require Import PrefixMatchRead PrefixMatch PrefixMatchAlias PureMoreTrace
  MotiveDeclHistory ShapeHistory ShapeSubmit ShapePublic.
From Joint Require ShapeDeclExact ShapeRun ShapeAlphaRange.
From Joint Require ShapeCross ShapeDeclApart ShapeBridge ShapeHistoryApart GateAdmit.
From Joint Require Import ShapeMixed ShapeHistoryApart.
From Joint Require ShapeHistoryWords ShapeAlphaTwins.
From Joint Require Import ShapeMixAdmit ShapeHistoryWords.
From Joint Require Import ShapeAuditPath.

From Joint Require Import ShapeAudit.
From Joint Require Import ShapePad.
From Joint Require Import ShapePadBound.
From Joint Require ShapeTwo.

From Joint Require ShapePadGame.
From Joint Require Import GroupTrace.
From Joint Require GroupLower GroupUpper GroupProbe PairMask PairTrace PairUpper.
From Joint Require Import GroupBinary.
From Joint Require Import GroupUniform.
From Joint Require Import GroupPartition.
From Joint Require GroupOptimum GroupBatch.

Definition skew {A:Type} (r:list bool -> A) :=
  exists b w, length w=5 /\ forall v, length v=5 -> r (b::v) = r (negb b::w).

Lemma constant {A:Type} (r:list bool -> A) :
  (forall w v, length w=6 -> length v=6 -> r w=r v) -> skew r.
Proof.
  intro eq. exists false,(repeat false 5).
  split;[reflexivity|intros v len;apply eq;cbn [length];auto].
Qed.

Lemma miss p u : exists w, length w=5 /\ cmp p w u true <= 4.
Proof.
  destruct u as [|[|a b] r].
  - exists (repeat false 5). split;[reflexivity|]. change (3<=4). lia.
  - exists (repeat false 5). split;[reflexivity|]. change (4<=4). lia.
  - exists (true::repeat false 4). split;[reflexivity|]. change (4<=4). lia.
Qed.

Lemma low_turn p w u : cmp p (false::w) (fork leaf u) true = 3+right_depth (inside p w).
Proof. rewrite descend,GroupProbe.left. reflexivity. Qed.

Lemma high_turn p w u :
  cmp p (true::w) (fork leaf u) true = S (Nat.max 8 (cmp p w u true)).
Proof. reflexivity. Qed.

Definition block b w z := length z=6 /\ (z=negb b::w \/ exists v, z=b::v).

Lemma inner_split p u f : 10<=f ->
  exists b w, length w=5 /\
    ((forall z, block b w z -> cmp p z u true+2<Nat.min f 12) \/
     (forall z, block b w z -> f<=cmp p z u true+2)).
Proof.
  intro ten. destruct u as [|[|x y] r].
  - exists false,(false::repeat false 4). split;[reflexivity|left].
    intros z [_ [->|[v ->]]];cbn [negb];rewrite GroupProbe.left;
      cbn [inside app turns right_depth];lia.
  - destruct (le_dec f 11) as [small|large].
    + exists true,(repeat true 5). split;[reflexivity|right].
      intros z [_ [->|[v ->]]];cbn [negb].
      * rewrite low_turn. destruct p;change (f<=3+6+2);lia.
      * rewrite high_turn. lia.
    + destruct (miss p r) as [w [len low]].
      exists false,w. split;[assumption|left].
      intros z [sz [->|[v ->]]];cbn [negb] in *.
      * rewrite high_turn. lia.
      * rewrite low_turn. cbn [length] in sz. pose proof (short p v). lia.
  - destruct (miss p (fork x y)) as [w [len low]].
    exists true,w. split;[assumption|left].
    intros z [_ [->|[v ->]]];cbn [negb].
    + rewrite descend. lia.
    + change (4+2<Nat.min f 12). lia.
Qed.

Print Assumptions constant.
Print Assumptions miss.
Print Assumptions low_turn.
Print Assumptions high_turn.
Print Assumptions inner_split.
