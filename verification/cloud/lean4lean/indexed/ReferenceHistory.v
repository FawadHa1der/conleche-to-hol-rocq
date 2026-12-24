(** A declaration anywhere in an accepted batch can be referenced
    in the resulting checker. Subsequent entries cannot shadow it. *)
(** A complete synthesis test at the original bottom interpretation.
    Bottom itself is a product, but its domain is a sort. A translated
    argument can only have a type convertible to a product. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows StratChain Universal WeakHead LabelledProgram
  CallReader ArrowReader ArrowMachine.
From Joint Require DLeafSimple DLeafDecide DLeafMachine DLeafRealize SafeBeta.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import BottomWorld.

From Joint Require BottomProgram BottomAdmit BottomCompare BottomSelf BottomView.
From Joint Require Import PrefixMatchReplay PrefixMatchRead PrefixMatch PrefixMatchBridge
  PrefixMatchStream PrefixMatchAlias MotiveDeclHistory.
From Joint Require PrefixMatchInst BottomBatch BottomRun AfterBatch.

From Joint Require Import ReferenceType.
From Joint Require ReferenceInfer BottomCost BottomCheck BottomPublic AtomCost.
From LeanPort Require Import Primitives Declarations.

Definition packet n s a := BottomBatch.plain
  (AfterBatch.Build_item n s BottomWorld.bit (BottomSelf.ident a) (arr a a)).

Lemma lookup env xs p : BottomBatch.independent env xs -> In p xs ->
  find_decl (BottomBatch.key p) (BottomBatch.install env xs)=Some (BottomBatch.declaration p).
Proof.
  induction xs as [|q xs ih];[intros _ []|].
  rewrite BottomRun.independent_cons. intros [ok [fresh _]] [<-|hit].
  - cbn [BottomBatch.install]. rewrite BottomBatch.lookup,name_eqb_refl. reflexivity.
  - cbn [BottomBatch.install]. rewrite BottomBatch.lookup.
    destruct (name_eqb (BottomBatch.key p) (BottomBatch.key q)) eqn:e.
    + apply name_eqb_eq in e. apply BottomBatch.fresh in fresh as [absent _].
      exfalso. apply absent. rewrite <-e. now apply in_map.
    + exact (ih ok hit).
Qed.

Lemma installed env xs n s a : BottomBatch.independent env xs -> In (packet n s a) xs ->
  ReferenceInfer.present (BottomBatch.install env xs) n s a.
Proof. intros ok hit. exact (lookup ok hit). Qed.

Theorem run env xs f ds n s a :
  chunks env -> realizable env -> Forall (BottomBatch.ready env) xs ->
  In (packet n s a) xs -> BottomRun.execute f env xs=Accept ds ->
  certifiable ds /\ ReferenceInfer.present ds n s a /\
  find_decl n env=None /\ name_mem n reserved_names=false /\
  BottomAdmit.cost s (BottomSelf.ident a) (arr a a)<=f.
Proof.
  intros c old dep mem success.
  destruct (proj1 (@BottomRun.checked env xs f ds c dep) (conj old success))
    as [-> [cert [safe room]]].
  apply (@BottomRun.accepted env xs f _ (BottomRun.loaded c old dep)) in success as [ok _].
  split;[assumption|]. split;[exact (installed ok mem)|].
  apply BottomRun.limit_spec in room.
  destruct ok as [_ all]. rewrite Forall_forall in all,safe,room.
  exact (conj (proj1 (all _ mem)) (conj (safe _ mem) (room _ mem))).
Qed.

Print Assumptions lookup.
Print Assumptions installed.
Print Assumptions run.
