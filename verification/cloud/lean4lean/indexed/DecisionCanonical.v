(** Once a guard has the declared fibre, a terminating guard cannot
    miss. A typed closed decision can take only the left continuation.
    This theorem does not assume that well-typed guards terminate. *)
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
From Joint Require Import DecisionTyping DecisionIndex.
From Joint Require DecisionRigid Reopen.

Section History.
Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E).
Let wf := VEnvDeclsWF_to_VEnvWF (PrefixMatchBridge.history state).
Context {U:nat} {G:list VExpr} (ctx:VCtxWF E U G).

Lemma prefix ps d xs : forall e Y, read ps d (core_apps e xs) = Some Y ->
  VExprWF E U G Y -> exists X, read ps d e = Some X /\ VExprWF E U G X.
Proof.
  induction xs as [|a xs ih];intros e Y ry ty;[now exists Y|].
  destruct (ih (EApp e a) Y ry ty) as (X & rx & T & h).
  cbn [read] in rx. destruct (read ps d e) as [F|],(read ps d a) as [A|];try discriminate.
  injection rx as <-. destruct (VHasType_app_inv wf ctx h) as (B & C & fh & arg).
  exists F. split;[reflexivity|]. eexists. exact fh.
Qed.

Theorem classified ps d p t u X :
  read ps d (test p t) = Some X -> VHasType E U G X required_type ->
  ends t u -> exists b, answer u = Some b.
Proof.
  intros rx ty run.
  destruct (final_type formed state ctx rx ty run) as [Y [ry endpt]].
  pose proof (proj2 (test_normal p u) (proj2 run)) as nf.
  rewrite <- (action p u). unfold tag_of.
  destruct (DecisionCost.head p u []) as [(b & ys & s)|(n & bi & a & h & ys & s)];
    rewrite app_nil_r in s;pose proof (Reopen.spine_rebuild s) as eq.
  - change (core_apps (TwinStep.ctor b one) ys = test p u) in eq.
    rewrite <-eq in ry. rewrite s. destruct ys as [|x xs];[exists b;destruct b;reflexivity|].
    destruct (@prefix ps d xs (EApp (TwinStep.ctor b one) x) Y ry
      (ex_intro _ required_type endpt)) as (W & rw & T & hw).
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
End History.

Section Results.
Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E).
Context {ps:list name} {g:Syntax.context} {d:nat} {p:nat -> expr} {q:nat -> VExpr}.

Theorem no_repair U G a n y z : VCtxWF E U G ->
  trace ps g p a n y z -> obligations E U G ps d p q a -> y = z.
Proof.
  intros ctx t. induction t as [a n y leaf|t l r u m ck tag|t l r u b m n y z ck tag _ ih];
    [reflexivity| |].
  - intros [[X [rx ty]] _]. destruct (classified formed state ctx rx ty (proj1 ck))
      as [b yes]. congruence.
  - intros [_ [left right]]. apply ih. destruct b;assumption.
Qed.

Theorem exact U G a X Y : VCtxWF E U G -> slots g d -> reads ps d p q -> valid d a ->
  read ps d (compile p a) = Some X -> VHasType E U G X goal ->
  ((exists f y, whnf f ds ps g (compile p a) = Accept y /\ read ps d y = Some Y) <->
   VWHRedS E U (rules ds) G X Y /\ VWHNF E U (rules ds) G Y).
Proof.
  intros ctx loc rd ok rx ty. rewrite (@active_value ps g d p q a X Y E U G loc rd ok rx).
  pose proof (proj1 (DecisionTyping.tree formed state ctx rd ok rx) ty) as all.
  split.
  - intros [f [y [run ry]]]. apply (proj1 (@DecisionTrace.value ps g d p q a f y loc rd ok)) in run.
    destruct run as [n [z [t le]]]. rewrite (no_repair ctx t all) in ry. now exists n,y,z.
  - intros (n & y & z & t & rz). exists n,y. split;[|now rewrite (no_repair ctx t all)]. apply (proj2 (@DecisionTrace.value ps g d p q a n y loc rd ok)). exists n,z. auto.
Qed.
End Results.

(** Closed term context, arbitrary universe count. The only guards
    that must terminate are those along the leftmost dynamic path.
    A static menu at the end still follows its own encoded choices. *)
Fixpoint leftmost a :=
  match a with
  | bundle m => wh_halts (forget (SwitchTree.chosen m))
  | ask t l r => wh_halts (forget t) /\ leftmost l
  end.

Section Closed.
Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E).
Context {U:nat} {ps:list name} {d:nat} {p:nat -> expr} {q:nat -> VExpr}.

Theorem forced t u X :
  read ps d (test p t) = Some X -> VHasType E U [] X required_type ->
  ends t u -> answer u = Some true.
Proof.
  intros rx ty run.
  destruct (@classified tr E formed state U [] I ps d p t u X rx ty run) as [b hit].
  now rewrite hit,(must_choose_left formed state rx ty run hit).
Qed.

Theorem plan a : obligations E U [] ps d p q a -> (terminates a <-> leftmost a).
Proof.
  induction a as [m|t l ih r jh];intro all.
  - split;[intro h;inversion h;assumption|apply done].
  - destruct all as [[X [rx ty]] [ol or]]. cbn [leftmost]. rewrite <- (ih ol),<-ends_iff.
    split.
    + intro h. inversion h as [|? ? ? u run tag|? ? ? u b run tag after];subst.
      * rewrite (forced rx ty run) in tag;discriminate.
      * rewrite (forced rx ty run) in tag. injection tag as <-. split;[now exists u|exact after].
    + intros [[u run] after]. exact (@hit t l r u true run (forced rx ty run) after).
Qed.

Theorem closed g a X : slots g d -> reads ps d p q -> valid d a ->
  read ps d (compile p a) = Some X -> VHasType E U [] X goal ->
  ((exists f y, whnf f ds ps g (compile p a) = Accept y) <-> leftmost a).
Proof.
  intros loc rd ok rx ty. rewrite (DecisionTree.halts loc rd ok). apply plan.
  exact (proj1 (@DecisionTyping.tree tr E formed state U [] I ps d p q rd a ok X rx) ty).
Qed.
End Closed.

Print Assumptions prefix.
Print Assumptions classified.
Print Assumptions no_repair.
Print Assumptions exact.
Print Assumptions forced.
Print Assumptions plan.
Print Assumptions closed.
