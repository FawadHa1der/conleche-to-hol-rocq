(** Typing and delta-beta composition for any route through a certified table. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas SubstTheory StrongTyping PatternConfluence
  EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows LabelledProgram CallReader BottomWorld BottomView
  PrefixMatchAlias PrefixMatch PrefixMatchBridge PrefixMatchStream
  MotiveDeclHistory SeedTower.
From Joint Require BottomAdmit BottomHistory BottomProgram DLeafSimple DLeafDecide DLeafMachine
  AtomProof SeedDelta SpineInfer SpineType BottomCheck AfterRun BottomEntry.
From Front Require HeadStep.
From Least Require Install Domain.
From Weave Require Import Series.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Local Abbreviation derives := (typed (DLeafSimple.compatible bit)).

Fixpoint contract (ws:list item) (x:tm tree):=
  match ws with
  | []=>x
  | i::tail=>Arrows.sub 0 (contract tail x) (rhs i)
  end.

Section History.
Variables (ds:list item) (tr:list VDecl) (E:VEnv).
Let env:=rows ds.
Hypothesis state:certified env tr E.
Let wf:=VEnvDeclsWF_to_VEnvWF (history state).
Let data:=proj1 (cert ds) (ex_intro _ tr (ex_intro _ E state)).

Lemma delta G name src dst v : derives [src] v dst ->
  find_decl name env=Some (entry exposed name [] (paint (arr src dst)) (Domain.value src v)) ->
  VIsDefEq E 0 (telescope G) (VConst name []) (labelled B (Arrows.lam src v))
    (VForallE (A src) (A dst)).
Proof.
  intros ty hit. assert (scope:Arrows.scoped 0 (Arrows.lam src v)) by exact (DLeafMachine.scope ty).
  pose proof (@BottomAdmit.read_body _ scope) as read_v. rewrite BottomView.lambda in read_v.
  rewrite <-fork.
  exact (@SeedDelta.delta _ tr E G (pieces ds) state name exposed (arr src dst)
    (Domain.value src v) _ hit eq_refl read_v).
Qed.
Lemma beta G src dst v x : derives [src] v dst ->
  VHasType E 0 (telescope G) (labelled B x) (A src) ->
  VIsDefEq E 0 (telescope G) (labelled B (Arrows.app (Arrows.lam src v) x))
    (labelled B (Arrows.sub 0 x v)) (A dst).
Proof.
  intros ty arg. assert (inside:derives (src::G) v dst).
  { apply AtomProof.of_synth.
    change (DLeafDecide.synth bit ([src]++G) v=Some (DLeafSimple.classify bit dst)).
    rewrite Install.context by exact (DLeafMachine.scope ty). now apply DLeafDecide.computes. }
  pose proof (VDF_beta (@BottomProgram.sound E wf 0 _ _ _ inside) arg) as step.
  rewrite labelled_beta. rewrite BottomWorld.fixed in step. exact step.
Qed.

(** A selected route may skip rows or visit a row repeatedly. *)
Theorem composed a ws d G x : route a ws d -> incl ws ds -> derives G x a ->
  VIsDefEq E 0 (telescope G) (SpineInfer.readback (path ws) x)
    (labelled B (contract ws x)) (A d).
Proof.
  intros chain. induction chain as [|i ws chain ih]; intros sub arg.
  - exact (@BottomProgram.sound E wf 0 G x a arg).
  - assert (mem:In i ds) by (apply sub;now left).
    assert (tail:incl ws ds) by (intros j ok;apply sub;now right).
    pose proof (ih tail arg) as inner.
    pose proof (proj1 (Forall_forall valid ds) (proj2 data) i mem) as ty.
    pose proof (@installed ds (proj1 data) i mem) as hit.
    pose proof (VDF_appDF (@delta G _ _ _ _ ty hit) inner) as outer.
    rewrite BottomWorld.fixed in outer.
    exact (VDF_trans outer (@beta G _ _ _ _ ty (VIsDefEq_refl_r inner))).
Qed.

Theorem argument a ws d G x : route a ws d -> incl ws ds ->
  (VHasType E 0 (telescope G) (SpineInfer.readback (path ws) x) (A d) <-> derives G x a).
Proof.
  intros chain sub. split.
  - induction chain as [|i ws chain ih];intro call.
    + apply (@BottomProgram.exact_type E wf (safe state) 0 G x a). exact call.
    + pose proof (@SpineType.lookup _ tr E G _ state
        (@found ds (i::ws) (proj1 data) sub)) as decls.
      apply ih;[intros j ok;apply sub;now right|].
      exact (@SpineType.argument E wf (safe state) 0 G (edge i) (path ws) x
        (Forall_inv decls) (ex_intro _ _ call)).
  - intro arg. exact (VIsDefEq_refl_l (@composed a ws d G x chain sub arg)).
Qed.
End History.

Theorem correspondence ds G x d f :
  executes ds G x d f <->
  charge ds G x d<=f /\ Forall free ds /\ exists tr E,certified (rows ds) tr E /\
    VHasType E 0 (telescope G) (SpineInfer.readback (path ds) x) (A d).
Proof.
  unfold executes,charge. rewrite Nat.max_lub_iff. split.
  - intros (e & install & check). apply public in install as (nd & fr & ok & le & ->).
    destruct (proj2 (cert ds) (conj nd ok)) as (tr & E & state).
    destruct (proj1 (@SpineType.checking _ tr E state _ G x d f
      (@found ds ds nd (incl_refl _))) check) as [room call].
    split;[auto|]. split;[exact fr|]. exists tr,E. exact (conj state call).
  - intros [[le room] [fr (tr & E & state & call)]].
    destruct (proj1 (cert ds) (ex_intro _ tr (ex_intro _ E state))) as [nd ok].
    exists (rows ds). split.
    + rewrite public. auto.
    + exact (proj2 (@SpineType.checking _ tr E state _ G x d f
        (@found ds ds nd (incl_refl _))) (conj room call)).
Qed.

Theorem exact a ds d G x f : route a ds d ->
  (executes ds G x d f <->
  charge ds G x d<=f /\ NoDup (names ds) /\ Forall free ds /\ Forall valid ds /\ derives G x a).
Proof.
  intro chain. rewrite correspondence. split.
  - intros [le [fr (tr & E & state & call)]].
    destruct (proj1 (cert ds) (ex_intro _ tr (ex_intro _ E state))) as [nd ok].
    repeat split;try assumption.
    exact (proj1 (@argument ds tr E state a ds d G x chain (incl_refl _)) call).
  - intros (le & nd & fr & ok & ty). destruct (proj2 (cert ds) (conj nd ok)) as (tr & E & state).
    split;[assumption|]. split;[assumption|]. exists tr,E.
    exact (conj state (proj2 (@argument ds tr E state a ds d G x chain (incl_refl _)) ty)).
Qed.

Print Assumptions delta.
Print Assumptions beta.
Print Assumptions composed.
Print Assumptions argument.
Print Assumptions correspondence.
Print Assumptions exact.
