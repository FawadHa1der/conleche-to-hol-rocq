(** Interpret the installed rows before rewriting. Each public query
    uses two deltas and two betas. If the stored term is closed, the
    last substitution is inert even for an open argument. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas SubstTheory StrongTyping PatternConfluence
  EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows LabelledProgram CallReader BottomWorld BottomView
  BottomSelf PrefixMatchAlias PrefixMatch PrefixMatchBridge PrefixMatchStream
  MotiveDeclHistory SeedTower.
From Joint Require BottomAdmit BottomHistory BottomProgram DLeafSimple DLeafDecide DLeafMachine
  AtomProof SeedAdmit SeedDelta ComposeCert.
From Live Require Twins.
From Least Require Import Install.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition invoke x:=VApp (VConst Twins.c []) x.
Definition request:=invoke (labelled B (ident Twins.a)).
Definition forward:=VLam (A Twins.b) (VApp (VConst Twins.z []) (VBVar 0)).

Lemma link : read [] 0 Twins.link=Some forward.
Proof. reflexivity. Qed.

Lemma observe : read [] 0 query=Some request.
Proof. reflexivity. Qed.

Lemma pieces u t : chunks (rows u t).
Proof. apply constant_ok,constant_ok,nil_ok. Qed.

Lemma first_row u t : certifiable [first u t] <->
  typed (DLeafSimple.compatible bit) [Twins.b] t u.
Proof.
  unfold first,Twins.lam,signature. rewrite <-BottomView.lambda,<-inside.
  change (certifiable (BottomAdmit.add [] Twins.z exposed (Arrows.lam Twins.b t)
    (arr Twins.b u)) <-> DLeafDecide.synth bit [] (Arrows.lam Twins.b t)=Some (DLeafSimple.classify bit (arr Twins.b u))).
  rewrite (proj2 (BottomHistory.histories PrefixMatchBridge.start Twins.z exposed
    (Arrows.lam Twins.b t) (arr Twins.b u))).
  split;[intros [_ [no|ok]];[discriminate|assumption]|intros ok;split;[reflexivity|now right]].
Qed.

Lemma variable G : forall E,VHasType E 0 (telescope (Twins.b::G)) (VBVar 0) (A Twins.b).
Proof. intro E. apply VHasType_bvar. exact (@at_slot (Twins.b::G) 0 Twins.b eq_refl). Qed.

Lemma apply_z u t env tr E G x : certified env tr E ->
  find_decl Twins.z env=Some (first u t) ->
  VHasType E 0 (telescope G) x (A Twins.b) ->
  VHasType E 0 (telescope G) (VApp (VConst Twins.z []) x) (A u).
Proof.
  intros state hit arg.
  pose proof (@SeedDelta.constant env tr E G state Twins.z exposed (arr Twins.b u)
    (Twins.lam (body t)) hit) as op.
  rewrite fork in op. pose proof (VHasType_app op arg) as yes. now rewrite BottomWorld.fixed in yes.
Qed.

Theorem cert u t : certifiable (rows u t) <->
  typed (DLeafSimple.compatible bit) [Twins.b] t u.
Proof.
  rewrite <-first_row. split.
  - intro whole. apply (proj2 (BottomHistory.validation (constant_ok _ _ _ _ _ nil_ok))).
    exact (proj1 (@SeedAdmit.peel [first u t] Twins.c exposed (arr Twins.b u)
      Twins.link (realize whole))).
  - intros (tr & E & state).
    refine (certify_body state (eq_refl : find_decl Twins.c [first u t]=None)
      (BottomAdmit.read_header (arr Twins.b u)) link exposed _).
    rewrite fork. pose proof (VEnvDeclsWF_to_VEnvWF (history state)) as wf.
    apply (VHasType_lam (formed wf 0 [] Twins.b)).
    exact (@apply_z u t [first u t] tr E [Twins.b] _ state eq_refl (variable [] E)).
Qed.

Theorem realized u t : realizable (rows u t) <->
  typed (DLeafSimple.compatible bit) [Twins.b] t u.
Proof. rewrite <- (BottomHistory.validation (pieces u t)). apply cert. Qed.

Theorem correspondence u t f : executes u t f <->
  charge u t<=f /\ certifiable (rows u t).
Proof. now rewrite general,cert. Qed.

Lemma shift n d t : Arrows.scoped d t ->
  vliftN n d (labelled B t)=labelled B t.
Proof.
  induction t as [i|a x ih|x ix y iy] in d|-*;cbn [Arrows.scoped].
  - intro lt. cbn [vliftN labelled]. unfold vliftVar. now rewrite (proj2 (Nat.ltb_lt _ _) lt).
  - intro sc. change (VLam (vliftN n d (A a)) (vliftN n (S d) (labelled B x))=
      VLam (A a) (labelled B x)). now rewrite stationary,ih.
  - intros [l r]. cbn [vliftN labelled]. now rewrite ix,iy.
Qed.

Lemma inert t x : Arrows.scoped 0 t -> vinst0 (labelled B t) x=labelled B t.
Proof.
  intro sc. rewrite <-(vinst0_vlift (labelled B t) x) at 2.
  unfold vlift. now rewrite shift.
Qed.

Section History.
Variables (u:Arrows.tree) (t:tm Arrows.tree) (tr:list VDecl) (E:VEnv).
Hypothesis state:certified (rows u t) tr E.
Let wf:=VEnvDeclsWF_to_VEnvWF (history state).

Lemma body_type G :
  typed (DLeafSimple.compatible bit) (Twins.b::G) t u.
Proof.
  pose proof (proj1 (cert u t) (ex_intro _ tr (ex_intro _ E state))) as ty.
  apply AtomProof.of_synth.
  change (DLeafDecide.synth bit ([Twins.b]++G) t=Some (DLeafSimple.classify bit u)).
  rewrite context by exact (DLeafMachine.scope ty). now apply DLeafDecide.computes.
Qed.

Lemma unroll G x : VHasType E 0 (telescope G) x (A Twins.b) ->
  VIsDefEq E 0 (telescope G) (invoke x) (VApp (VConst Twins.z []) x) (A u).
Proof.
  intro arg.
  pose proof (@SeedDelta.delta _ tr E G (pieces u t) state Twins.c exposed
    (arr Twins.b u) Twins.link _ eq_refl eq_refl link) as op.
  rewrite fork in op. pose proof (VDF_appDF op arg) as delta. rewrite BottomWorld.fixed in delta.
  pose proof (@apply_z u t _ tr E (Twins.b::G) _ state eq_refl (variable G E)) as yes.
  pose proof (VDF_beta yes arg) as beta.
  rewrite BottomWorld.fixed in beta.
  change (VIsDefEq E 0 (telescope G) (VApp forward x)
    (VApp (VConst Twins.z []) (vliftN 0 0 x)) (A u)) in beta.
  rewrite vliftN_zero in beta. exact (VDF_trans delta beta).
Qed.

Theorem apply_body G x : VHasType E 0 (telescope G) x (A Twins.b) ->
  VIsDefEq E 0 (telescope G) (invoke x) (vinst0 (labelled B t) x) (A u).
Proof.
  intro arg. refine (VDF_trans (@unroll G x arg) _).
  pose proof (body_type G) as ty.
  assert (sc:Arrows.scoped 0 (Arrows.lam Twins.b t)).
  { exact (DLeafMachine.scope (body_type [])). }
  pose proof (@BottomAdmit.read_body _ sc) as read_t. rewrite BottomView.lambda in read_t.
  pose proof (@SeedDelta.delta _ tr E G (pieces u t) state Twins.z exposed
    (arr Twins.b u) _ _ eq_refl eq_refl read_t) as op.
  rewrite fork in op. pose proof (VDF_appDF op arg) as delta. rewrite BottomWorld.fixed in delta.
  pose proof (@BottomProgram.sound E wf 0 _ t u ty) as inside.
  pose proof (VDF_beta inside arg) as beta.
  rewrite BottomWorld.fixed in beta. exact (VDF_trans delta beta).
Qed.

Theorem constant G x : Arrows.scoped 0 t -> VHasType E 0 (telescope G) x (A Twins.b) ->
  VIsDefEq E 0 (telescope G) (invoke x) (labelled B t) (A u).
Proof.
  intros sc arg. pose proof (@apply_body G x arg) as eq. now rewrite inert in eq.
Qed.

Theorem result : Arrows.scoped 0 t ->
  VIsDefEq E 0 [] request (labelled B t) (A u).
Proof.
  intro sc. exact (@constant [] _ sc (@ComposeCert.identity E [] Twins.a wf)).
Qed.

Theorem query_type : VHasType E 0 [] request (A u).
Proof.
  exact (VIsDefEq_refl_l (@unroll [] _ (@ComposeCert.identity E [] Twins.a wf))).
Qed.
End History.

Theorem query_cert u t f : executes u t f <->
  charge u t<=f /\ exists tr E,certified (rows u t) tr E /\ VHasType E 0 [] request (A u).
Proof.
  rewrite correspondence. split.
  - intros (le & tr & E & state). split;[exact le|]. exists tr,E. exact (conj state (query_type state)).
  - intros (le & tr & E & state & _). split;[exact le|]. now exists tr,E.
Qed.

Print Assumptions link.
Print Assumptions observe.
Print Assumptions pieces.
Print Assumptions first_row.
Print Assumptions variable.
Print Assumptions apply_z.
Print Assumptions cert.
Print Assumptions realized.
Print Assumptions correspondence.
Print Assumptions shift.
Print Assumptions inert.
Print Assumptions body_type.
Print Assumptions unroll.
Print Assumptions apply_body.
Print Assumptions constant.
Print Assumptions result.
Print Assumptions query_type.
Print Assumptions query_cert.
