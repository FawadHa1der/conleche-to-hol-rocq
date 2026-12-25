(** The generalized one-row experiment has a certificate in the
    original environment. Its argument can be open in a telescope. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas SubstTheory StrongTyping PatternConfluence
  EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows LabelledProgram CallReader BottomWorld BottomView
  PrefixMatchAlias PrefixMatch PrefixMatchBridge PrefixMatchStream
  MotiveDeclHistory SeedTower.
From Joint Require BottomAdmit BottomHistory BottomProgram DLeafSimple DLeafDecide DLeafMachine
  AtomProof SeedDelta SpineInfer SpineType BottomCheck.
From Front Require HeadStep.
From Live Require Twins.
From Least Require Install.
From Least Require Import Domain.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition invoke x:=VApp (VConst Twins.z []) x.
Definition query x:=HeadStep.call Twins.z (body x).
Definition path a u:=[SpineInfer.link Twins.z a u].
Definition charge a u t G x:=
  Nat.max (bill a u t) (BottomCheck.price (SpineInfer.cost (path a u) G x) u).
Definition executes a u t G x f:=
  exists env,check_declarations f [] (inputs a u t)=Accept env /\
    check f env [] (ctx G) (query x) (paint u)=Accept tt.

Lemma pieces a u t : chunks (rows a u t).
Proof. apply constant_ok,nil_ok. Qed.

Theorem cert a u t : certifiable (rows a u t) <->
  typed (DLeafSimple.compatible bit) [a] t u.
Proof.
  unfold rows,value. rewrite <-BottomView.lambda,<-inside.
  change (certifiable (BottomAdmit.add [] Twins.z exposed (Arrows.lam a t)
    (arr a u)) <-> DLeafDecide.synth bit [] (Arrows.lam a t)=Some (DLeafSimple.classify bit (arr a u))).
  rewrite (proj2 (BottomHistory.histories PrefixMatchBridge.start Twins.z exposed
    (Arrows.lam a t) (arr a u))).
  split;[intros [_ [no|ok]];[discriminate|assumption]|intros ok;split;[reflexivity|now right]].
Qed.

Theorem realized a u t : realizable (rows a u t) <->
  typed (DLeafSimple.compatible bit) [a] t u.
Proof. rewrite <- (BottomHistory.validation (pieces a u t)). apply cert. Qed.

Lemma found a u t : Forall (SpineInfer.found (rows a u t)) (path a u).
Proof. constructor;[exists exposed,(value a t);reflexivity|constructor]. Qed.

Section Interpretation.
Variables (a u:Arrows.tree) (t:tm Arrows.tree) (tr:list VDecl) (E:VEnv).
Hypothesis state:certified (rows a u t) tr E.
Let wf:=VEnvDeclsWF_to_VEnvWF (history state).

Lemma weaken G :
  typed (DLeafSimple.compatible bit) (a::G) t u.
Proof.
  pose proof (proj1 (cert a u t) (ex_intro _ tr (ex_intro _ E state))) as ty.
  apply AtomProof.of_synth.
  change (DLeafDecide.synth bit ([a]++G) t=Some (DLeafSimple.classify bit u)).
  rewrite Install.context by exact (DLeafMachine.scope ty). now apply DLeafDecide.computes.
Qed.

Theorem apply_body G x : VHasType E 0 (telescope G) x (A a) ->
  VIsDefEq E 0 (telescope G) (invoke x) (vinst0 (labelled B t) x) (A u).
Proof.
  intro arg. pose proof (weaken G) as ty.
  assert (sc:Arrows.scoped 0 (Arrows.lam a t)) by exact (DLeafMachine.scope (weaken [])).
  pose proof (@BottomAdmit.read_body _ sc) as read_t. rewrite BottomView.lambda in read_t.
  pose proof (@SeedDelta.delta _ tr E G (pieces a u t) state Twins.z exposed
    (arr a u) (value a t) _ eq_refl eq_refl read_t) as op.
  rewrite fork in op. pose proof (VDF_appDF op arg) as delta. rewrite BottomWorld.fixed in delta.
  pose proof (@BottomProgram.sound E wf 0 _ t u ty) as inside_t.
  pose proof (VDF_beta inside_t arg) as beta.
  rewrite BottomWorld.fixed in beta. exact (VDF_trans delta beta).
Qed.

Theorem argument G x :
  VHasType E 0 (telescope G) (invoke (labelled B x)) (A u) <->
    typed (DLeafSimple.compatible bit) G x a.
Proof.
  split.
  - intro call. pose proof (@SpineType.lookup _ tr E G _ state (found a u t)) as decls.
    apply (@BottomProgram.exact_type E wf (safe state) 0 G x a).
    exact (@SpineType.argument E wf (safe state) 0 G (SpineInfer.link Twins.z a u) [] x
      (Forall_inv decls) (ex_intro _ _ call)).
  - intro ty. exact (VIsDefEq_refl_l (@apply_body G _ (@BottomProgram.sound E wf 0 G x a ty))).
Qed.
End Interpretation.

Theorem correspondence a u t G x f :
  executes a u t G x f <->
  charge a u t G x<=f /\ exists tr E,certified (rows a u t) tr E /\
    VHasType E 0 (telescope G) (invoke (labelled B x)) (A u).
Proof.
  unfold executes,charge. rewrite Nat.max_lub_iff. split.
  - intros (e & install & check). apply public in install as (le & ty & ->).
    destruct (proj2 (cert a u t) ty) as (tr & E & state).
    destruct (proj1 (@SpineType.checking _ tr E state _ G x u f (found a u t)) check) as [room call].
    split;[auto|]. exists tr,E. exact (conj state call).
  - intros [[le room] (tr & E & state & call)]. exists (rows a u t). split.
    + rewrite admitted,<-cert. split;[assumption|now exists tr,E].
    + exact (proj2 (@SpineType.checking _ tr E state _ G x u f (found a u t)) (conj room call)).
Qed.

Theorem exact a u t G x f :
  executes a u t G x f <->
  charge a u t G x<=f /\ typed (DLeafSimple.compatible bit) [a] t u /\
    typed (DLeafSimple.compatible bit) G x a.
Proof.
  rewrite correspondence,<-cert. split.
  - intros [le (tr & E & state & call)]. split;[assumption|]. split.
    + now exists tr,E.
    + exact (proj1 (@argument a u t tr E state G x) call).
  - intros [le [(tr & E & state) ty]]. split;[assumption|]. exists tr,E.
    exact (conj state (proj2 (@argument a u t tr E state G x) ty)).
Qed.

Print Assumptions pieces.
Print Assumptions cert.
Print Assumptions realized.
Print Assumptions found.
Print Assumptions weaken.
Print Assumptions apply_body.
Print Assumptions argument.
Print Assumptions correspondence.
Print Assumptions exact.
