(** Both directions of normalization on nested gates, including
    non-typable terms. No reduction of the written index is needed. *)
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
From Joint Require Import Gates GatesTrace.

Lemma route (E:VEnv) ps d p t u b X D L R :
  read ps d (test p t) = Some X -> ends t u -> answer u = Some b ->
  path ds (SyncTyping.node D X L R) (side b L R).
Proof.
  intros rd [r nf] choice.
  assert (raws : VRTClosure raw (test p t) (TwinStep.ctor b one)).
  { rewrite test_image. exists u. split;[assumption|symmetry;now apply DecisionActive.tag]. }
  destruct (@raw_reads ps d E 0 [] (rules ds) _ _ raws X rd) as [Y [ry link]].
  assert (out : Y = atom b [v]) by (destruct b;injection ry;auto).
  subst Y. refine (VRTC_tail _ (second [v] M L R D b [v] twin)).
  exact (forced (twin_demand _ _ _ _ _ twin) (proj1 (paths _ _ _ _ _ _) link)).
Qed.

Section Paths.
Context {ps:list name} {g:Syntax.context} {d:nat} {p:nat -> expr} {q:nat -> VExpr}
  (loc:slots g d) (rd:reads ps d p q).

Theorem reflect (E:VEnv) a : ready ps d a -> forall X Y,
  read ps d (write p a) = Some X -> path ds X Y -> still ds Y -> terminates (erase a).
Proof.
  induction a as [m|i t l ih r jh]; intros ok X Y rx run nf.
  - exact (@DecisionActive.reflect ps g d p q loc rd E _ (erase_valid ok) X Y rx run nf).
  - destruct ok as [[D ri] [_ [vl vr]]].
    destruct (Gates.readable rd vl) as [L rl],(Gates.readable rd vr) as [R rr].
    destruct (@paint_read ps t 0 d p q rd (Nat.le_0_l d)) as [T rt].
    cbn [write] in rx. rewrite (SyncTyping.reading (t:=test p t) ri rt rl rr) in rx.
    injection rx as <-.
    destruct (termination run nf) as [acc tail].
    destruct (@recover E ps d p T (descend (twin_demand [v] M L R D twin) acc) t rt)
      as [u endpt].
    destruct (answer u) as [b|] eqn:choice.
    + apply (@hit t (erase l) (erase r) u b endpt choice).
      pose proof (tail _ (@route E ps d p t u b T D L R rt endpt choice)) as after.
      destruct b;[exact (ih vl L Y rl after nf)|exact (jh vr R Y rr after nf)].
    + exact (@miss t (erase l) (erase r) u endpt choice).
Qed.

Theorem projection (E:VEnv) a n y z : log ps g p a n y z ->
  ready ps d a -> forall X, read ps d (write p a) = Some X ->
  exists Y Z, read ps d y = Some Y /\ read ps d z = Some Z /\
    path ds X Y /\ (Y = Z \/ repair ds Y Z) /\ still ds Z.
Proof.
  induction 1 as [a n y leaf|i t l r u m ck tag|i t l r u b m n y z ck tag _ ih];
    intros ok X rx.
  - exact (DecisionTrace.projection loc rd E (static leaf) (erase_valid ok) rx).
  - destruct ok as [[D ri] [_ [vl vr]]]. destruct ck as [[steps nf] _].
    destruct (Gates.readable rd vl) as [L rl],(Gates.readable rd vr) as [R rr].
    destruct (@paint_read ps t 0 d p q rd (Nat.le_0_l d)) as [T rt].
    cbn [write] in rx |- *. rewrite (SyncTyping.reading (t:=test p t) ri rt rl rr) in rx |- *.
    injection rx as <-.
    assert (r0 : VRTClosure raw (test p t) (test p u)) by (rewrite test_image;now exists u).
    destruct (@raw_reads ps d E 0 [] (rules ds) _ _ r0 T rt) as [B [rb h]].
    destruct (prepend (twin_demand [v] M L R D twin)
      (proj1 (paths _ _ _ _ _ _) h) (stopped rb nf)) as [out fixup].
    + discriminate.
    + intros us M' l' r' i' c vs _. apply (JointStop.no_atom rb). now rewrite action.
    + rewrite (SyncTyping.reading ri rb rl rr). do 2 eexists. split;[reflexivity|]. split;[reflexivity|].
      exact (conj VRTC_rfl (conj (or_intror fixup) out)).
  - destruct ok as [[D ri] [_ [vl vr]]].
    destruct (Gates.readable rd vl) as [L rl],(Gates.readable rd vr) as [R rr].
    destruct (@paint_read ps t 0 d p q rd (Nat.le_0_l d)) as [T rt].
    cbn [write] in rx. rewrite (SyncTyping.reading (t:=test p t) ri rt rl rr) in rx.
    injection rx as <-.
    destruct (ih ltac:(destruct b;assumption) (side b L R) ltac:(destruct b;assumption))
      as (Y & Z & ry & rz & run & fixup & nf).
    exists Y,Z. split;[exact ry|]. split;[exact rz|]. split;[|now split].
    exact (VRTC_trans (@route E ps d p t u b T D L R rt (proj1 ck) tag) run).
Qed.

Theorem active_value a X Z E U G : ready ps d a -> read ps d (write p a) = Some X ->
  (VWHRedS E U (rules ds) G X Z /\ VWHNF E U (rules ds) G Z <->
    exists n y z, log ps g p a n y z /\ read ps d z = Some Z).
Proof.
  intros ok rx. split.
  - intros [r nf].
    pose proof (reflect E ok rx
      (proj1 (paths _ _ _ _ _ _) r) (proj1 (normal _ _ _ _ _) nf)) as endpt.
    destruct (GatesTrace.build loc rd ok endpt) as (n & y & z & t).
    destruct (projection E t ok rx) as (Y & W & _ & rz & before & after & stop).
    pose proof (unique_end (proj1 (paths _ _ _ _ _ _) r) (proj1 (normal _ _ _ _ _) nf)
      (VRTC_trans before (JointRest.finish after)) stop) as eq.
    subst W. now exists n,y,z.
  - intros (n & y & z & t & rz).
    destruct (projection E t ok rx) as (Y & W & _ & rw & before & after & stop).
    rewrite rw in rz. injection rz as <-. rewrite paths,normal.
    exact (conj (VRTC_trans before (JointRest.finish after)) stop).
Qed.

Theorem active a X E U G : ready ps d a -> read ps d (write p a) = Some X ->
  ((exists f y, whnf f ds ps g (write p a) = Accept y) <->
   exists Z, VWHRedS E U (rules ds) G X Z /\ VWHNF E U (rules ds) G Z).
Proof.
  intros ok rx. rewrite (GatesTrace.halts loc rd ok). split.
  - intro term. destruct (GatesTrace.build loc rd ok term) as (n & y & z & t).
    destruct (projection E t ok rx) as (Y & Z & _ & rz & _).
    exists Z. rewrite (active_value Z E U G ok rx). now exists n,y,z.
  - intros (Z & path & nf). exact (reflect E ok rx
      (proj1 (paths _ _ _ _ _ _) path) (proj1 (normal _ _ _ _ _) nf)).
Qed.
End Paths.

Print Assumptions route.
Print Assumptions reflect.
Print Assumptions projection.
Print Assumptions active_value.
Print Assumptions active.
