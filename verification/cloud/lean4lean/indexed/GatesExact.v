(** Canonicity in every fibre gives a strong erasure result. The first
    tree is typable. The second tree may replace every index by any
    readable expression, without preserving types or normalization. *)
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
From Joint Require Import Gates GatesTrace GatesActive GatesTyping.

Section History.
Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E)
  {U:nat} {G:list VExpr} (ctx:VCtxWF E U G).

Theorem classified ps d p t u X D :
  read ps d (test p t) = Some X -> VHasType E U G X (VApp (B v) D) ->
  ends t u -> exists b, answer u = Some b.
Proof.
  intros rx ty [steps normal].
  assert (r0 : VRTClosure raw (test p t) (test p u)) by (rewrite test_image;now exists u).
  destruct (@raw_reads ps d E U G (rules ds) _ _ r0 X rx) as [Y [ry path]].
  pose proof (VIsDefEq_refl_r (JointSafety.preserve formed state ctx path ty)) as endpt.
  pose proof (proj2 (test_normal p u) normal) as nf.
  rewrite <- (action p u). unfold tag_of.
  destruct (DecisionCost.head p u []) as [(b & ys & s)|(n & bi & a & h & ys & s)];
    rewrite app_nil_r in s;pose proof (Reopen.spine_rebuild s) as eq.
  - change (core_apps (TwinStep.ctor b one) ys = test p u) in eq.
    rewrite <-eq in ry. rewrite s. destruct ys as [|x xs];[exists b;destruct b;reflexivity|].
    destruct (@DecisionCanonical.prefix tr E state U G ctx ps d xs
      (EApp (TwinStep.ctor b one) x) Y ry
      (ex_intro _ (VApp (B v) D) endpt)) as (W & rw & T & hw).
    cbn [read] in rw. destruct (read ps d x) as [A|];try discriminate.
    assert (W = VApp (TwinTyped.leaf b v) A) by (destruct b;injection rw;auto).
    subst W. exfalso. exact (@DecisionRigid.no_leaf_app tr E formed state U G ctx b v A T hw).
  - change (core_apps (ELam n bi a h) ys = test p u) in eq.
    rewrite <-eq in nf,ry. exfalso. destruct ys as [|x xs].
    + change (read ps d (ELam n bi a h) = Some Y) in ry.
      cbn [read] in ry. destruct (read ps d a),(read ps (S d) h);try discriminate.
      injection ry as <-. exact (DecisionRigid.no_lambda formed state ctx endpt).
    + exact (nf _ (raw_spine xs (raw_root n bi a h x))).
Qed.

Context {ps:list name} {g:Syntax.context} {d:nat} {p:nat -> expr} {q:nat -> VExpr}
  (rd:reads ps d p q).

Theorem transport a n y z : log ps g p a n y z -> ready ps d a ->
  forall X, read ps d (write p a) = Some X -> VExprWF E U G X ->
  y = z /\ forall other, erase other = erase a -> log ps g p other n y y.
Proof.
  induction 1 as [a n y leaf|i t l r u m ck tag|i t l r u b m n y z ck tag _ ih];
    intros ok X rx wf.
  - split;[reflexivity|]. intros [v|] eq;[injection eq as ->|discriminate]. now constructor.
  - destruct ok as [[D ri] [_ [vl vr]]].
    destruct (Gates.readable rd vl) as [L rl],(Gates.readable rd vr) as [R rr].
    destruct (@paint_read ps t 0 d p q rd (Nat.le_0_l d)) as [T rt].
    cbn [write] in rx. rewrite (SyncTyping.reading (t:=test p t) ri rt rl rr) in rx.
    injection rx as <-.
    destruct (proj1 (parts formed state ctx _ _ _ _) wf) as (_ & ty & _).
    destruct (@classified ps d p t u T D rt ty (proj1 ck)) as [b hit]. congruence.
  - destruct ok as [[D ri] [_ [vl vr]]].
    destruct (Gates.readable rd vl) as [L rl],(Gates.readable rd vr) as [R rr].
    destruct (@paint_read ps t 0 d p q rd (Nat.le_0_l d)) as [T rt].
    cbn [write] in rx. rewrite (SyncTyping.reading (t:=test p t) ri rt rl rr) in rx.
    injection rx as <-.
    destruct (proj1 (parts formed state ctx _ _ _ _) wf) as (_ & _ & left & right).
    assert (w : VExprWF E U G (side b L R)) by (exists goal;destruct b;assumption).
    destruct (ih ltac:(destruct b;assumption) (side b L R) ltac:(destruct b;assumption) w)
      as [eq next].
    split;[exact eq|]. intros [|i' t' l' r'] same;[discriminate|].
    injection same as -> el er. apply (@selected ps g p i' t l' r' u b m n y y ck tag).
    apply next. destruct b;assumption.
Qed.

Context (loc:slots g d).

Theorem unchanged a other X : ready ps d a -> ready ps d other -> erase other = erase a ->
  read ps d (write p a) = Some X -> VExprWF E U G X ->
  forall f, whnf f ds ps g (write p a) = whnf f ds ps g (write p other).
Proof.
  intros ok ok' same rx wf f.
  destruct (Gates.sound loc rd ok f) as [bad|(y & h & _ & term)].
  - rewrite <- (Gates.public loc rd ok) in bad.
    rewrite bad. symmetry. apply (proj2 (threshold loc rd f ok')). rewrite same.
    exact (proj1 (threshold loc rd f ok) bad).
  - destruct (GatesTrace.build loc rd ok term) as (n & v' & z & t).
    pose proof (proj2 (transport t ok rx wf) other same) as t'.
    now rewrite (GatesTrace.exact_cost loc rd t ok),(GatesTrace.exact_cost loc rd t' ok').
Qed.

Theorem exact a X Y : ready ps d a -> read ps d (write p a) = Some X -> VExprWF E U G X ->
  ((exists f y, whnf f ds ps g (write p a) = Accept y /\ read ps d y = Some Y) <->
   VWHRedS E U (rules ds) G X Y /\ VWHNF E U (rules ds) G Y).
Proof.
  intros ok rx wf. rewrite (@GatesActive.active_value ps g d p q loc rd a X Y E U G ok rx).
  split.
  - intros (f & y & run & ry).
    destruct (proj1 (GatesTrace.value loc rd f y ok) run) as (n & z & t & _).
    rewrite (proj1 (transport t ok rx wf)) in ry. now exists n,y,z.
  - intros (n & y & z & t & rz). exists n,y. split.
    + apply (proj2 (GatesTrace.value loc rd n y ok)). exists n,z. auto.
    + now rewrite (proj1 (transport t ok rx wf)).
Qed.
End History.

Print Assumptions classified.
Print Assumptions transport.
Print Assumptions unchanged.
Print Assumptions exact.
