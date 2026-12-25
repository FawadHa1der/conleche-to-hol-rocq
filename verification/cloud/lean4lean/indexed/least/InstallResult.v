(** The original two rows, now with an arbitrary argument over a
    bottom telescope. The operational proof uses the full applied
    lambda. No commutation of substitution with early batching is
    needed, including when the static guard rejects the body. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas SubstTheory StrongTyping PatternConfluence
  EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows LabelledProgram CallReader ArrowReader ArrowMachine
  BottomWorld BottomView PrefixMatchAlias PrefixMatchBridge MotiveDeclHistory SeedTower.
From Joint Require BottomAdmit BottomProgram BottomNormal BottomCheck DLeafSimple DLeafDecide
  DLeafMachine AtomProof SeedDelta SpineInfer SpineType.
From Front Require Import HeadStep.
From Live Require Twins.
From Relay Require GraphResult.
From Least Require Install InstallCert RouteInstall.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Lemma applied_type u t G x :
  typed (DLeafSimple.compatible bit) [Twins.b] t u ->
  typed (DLeafSimple.compatible bit) G x Twins.b ->
  typed (DLeafSimple.compatible bit) G (RouteInstall.applied_term t x) u.
Proof.
  intros fn arg. apply (@elimT _ _ Twins.b);[|exact arg].
  apply introT,AtomProof.of_synth.
  change (DLeafDecide.synth bit ([Twins.b]++G) t=Some (DLeafSimple.classify bit u)).
  rewrite Install.context by exact (DLeafMachine.scope fn). now apply DLeafDecide.computes.
Qed.

Definition price u G x := BottomCheck.price
  (SpineInfer.cost [SpineInfer.link Twins.c Twins.b u] G x) u.

Section Site.
Variables (u:Arrows.tree) (t:tm Arrows.tree) (tr:list VDecl) (E:VEnv)
  (G:list Arrows.tree) (x:tm Arrows.tree).
Local Abbreviation env:=(Install.rows u t).
Local Abbreviation term:=(RouteInstall.applied_term t x).
Local Abbreviation call_x:=(call Twins.c (body x)).
Local Abbreviation request:=(InstallCert.invoke (labelled B x)).
Local Abbreviation typed_x:=(typed (DLeafSimple.compatible bit) G x Twins.b).
Hypothesis state:certified env tr E.
Let wf:=VEnvDeclsWF_to_VEnvWF (history state).

Lemma source : typed (DLeafSimple.compatible bit) [Twins.b] t u.
Proof. apply InstallCert.cert. now exists tr,E. Qed.

Lemma relation : typed_x ->
  VIsDefEq E 0 (telescope G) request (labelled B term) (A u).
Proof.
  intro arg.
  pose proof (@BottomProgram.sound E wf 0 G x Twins.b arg) as input.
  pose proof (@InstallCert.unroll u t tr E state G _ input) as first.
  assert (sc:Arrows.scoped 0 (Arrows.lam Twins.b t)) by exact (DLeafMachine.scope source).
  pose proof (@BottomAdmit.read_body _ sc) as read_t. rewrite BottomView.lambda in read_t.
  pose proof (@SeedDelta.delta _ tr E G (InstallCert.pieces u t) state Twins.z exposed
    (arr Twins.b u) _ _ eq_refl eq_refl read_t) as op.
  rewrite fork in op. pose proof (VDF_appDF op input) as delta. rewrite BottomWorld.fixed in delta.
  exact (VDF_trans first delta).
Qed.

Lemma declared : Forall (SpineInfer.found env) [SpineInfer.link Twins.c Twins.b u].
Proof. constructor;[exists exposed,Twins.link;reflexivity|constructor]. Qed.

Theorem typed_call : VHasType E 0 (telescope G) request (A u) <-> typed_x.
Proof.
  split;[|intro arg;exact (VIsDefEq_refl_l (relation arg))].
  intro ty. apply (@BottomProgram.exact_type E wf (PrefixMatchBridge.safe state) 0 G x Twins.b).
  pose proof (@SpineType.lookup env tr E G _ state declared) as ops.
  exact (@SpineType.argument E wf (PrefixMatchBridge.safe state) 0 G (SpineInfer.link Twins.c Twins.b u) [] x
    (Forall_inv ops) (ex_intro _ (A u) ty)).
Qed.

Theorem checking k : check k env [] (ctx G) call_x (paint u)=Accept tt <->
  price u G x<=k /\ typed_x.
Proof.
  rewrite <-typed_call.
  exact (@SpineType.checking env tr E state [SpineInfer.link Twins.c Twins.b u]
    G x u k declared).
Qed.

Lemma local_result f y : typed_x -> whnf f env [] (ctx G) call_x=Accept y ->
  whnf f env [] (ctx G) (body term)=Accept y.
Proof.
  intro arg. pose proof (DLeafMachine.scope (applied_type source arg)) as sc.
  assert (pg:program (ctx G) (body term)).
  { exists (length G),bottom,term. exact (conj (@GraphResult.bindings G) (conj sc eq_refl)). }
  rewrite (@RouteInstall.replace u t env (ctx G) [] x f env [] (RouteInstall.here u t) pg).
  destruct (3<=?f);[auto|discriminate].
Qed.

Theorem preserves f y : typed_x -> whnf f env [] (ctx G) call_x=Accept y ->
  exists v, y=body v /\ read [] (length G) y=Some (labelled B v) /\
    typed (DLeafSimple.compatible bit) G v u /\
    VIsDefEq E 0 (telescope G) request (labelled B v) (A u) /\
    forall pat,VWHNF E 0 pat (telescope G) (labelled B v).
Proof.
  intros arg run. pose proof (relation arg) as eq.
  pose proof (VIsDefEq_refl_r eq) as start.
  destruct (@BottomNormal.preserves E wf (PrefixMatchBridge.safe state) 0 G term env [] (ctx G) f y
    (@GraphResult.bindings G) (ex_intro _ (A u) start) (@local_result f y arg run))
    as (v & written & parsed & _ & results & done).
  pose proof (results _ start) as final.
  exists v. split;[exact written|]. split;[exact parsed|]. split.
  - exact (proj1 (@BottomProgram.exact_type E wf (PrefixMatchBridge.safe state) 0 G v u) (VIsDefEq_refl_r final)).
  - split;[exact (VDF_trans eq final)|intro pat;exact (proj2 (done pat))].
Qed.
End Site.

Theorem checked u t G x f :
  (exists e,check_declarations f [] (Install.inputs u t)=Accept e /\
    check f e [] (ctx G) (call Twins.c (body x)) (paint u)=Accept tt) <->
  Nat.max (Install.total u t) (price u G x)<=f /\
  typed (DLeafSimple.compatible bit) [Twins.b] t u /\
  typed (DLeafSimple.compatible bit) G x Twins.b.
Proof.
  rewrite Nat.max_lub_iff. split.
  - intros (e & decls & query). apply Install.public in decls as (room & ty & ->).
    destruct (proj2 (InstallCert.cert u t) ty) as (tr & E & state).
    apply (@checking u t tr E G x state) in query. tauto.
  - intros ([room fee] & ty & arg). exists (Install.rows u t).
    destruct (proj2 (InstallCert.cert u t) ty) as (tr & E & state).
    rewrite Install.public,(@checking u t tr E G x state). tauto.
Qed.

Print Assumptions applied_type.
Print Assumptions source.
Print Assumptions relation.
Print Assumptions declared.
Print Assumptions typed_call.
Print Assumptions checking.
Print Assumptions local_result.
Print Assumptions preserves.
Print Assumptions checked.
