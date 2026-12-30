(** Link the concrete generation and admission to the exact expressions
    read by the existing scanner. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping EnvDeclTheory.
From Joint Require Import PrefixMatchRead PrefixMatch PrefixMatchAlias
  PrefixMatchReplay PrefixMatchBridge MotiveDeclHistory CallReader.
From Reach Require Import Positive Probe.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition trace := [VDInduct (decl 1 (VLParam 0))].
Definition u1 := VLSucc VLZero.
Definition u2 := VLSucc u1.
Definition u3 := VLSucc u2.
Definition u4 := VLSucc u3.
Definition motive0 := VLam B (VSort u3).
Definition minor0 := VLam prop (VSort u2).
Definition observe t := VApp (VApp (VApp (VConst F [u4]) motive0) minor0) t.
Definition target := VForallE B (observe (VBVar 0)).
Definition value := VLam B (VSort u1).
Definition fresh := VDOpaque (semantic NameAnon 0 target value).

Theorem base_read : scan base = Some trace /\ realizable base /\
  rebuild base = Some model /\ corresponds base model.
Proof.
  assert (p : scan base = Some trace) by reflexivity.
  split; [exact p|]. split; [exists trace,model; exact (conj p Positive.history)|].
  exact (from_history p Positive.history).
Qed.

Theorem decoded :
  read [] 0 target1 = Some target /\ read [] 0 value1 = Some value /\
  scan (firstn 1 output) = Some [fresh] /\ scan output = Some (fresh :: trace).
Proof. repeat split; reflexivity. Qed.

Theorem necessary : realizable output -> VHasType model 0 [] value target.
Proof.
  intros (ts&E&r&h). rewrite (proj2 (proj2 (proj2 decoded))) in r.
  injection r as <-. inversion h as [|A E' d t step hist]; subst.
  rewrite (PrefixMatchReplay.unique hist Positive.history) in step.
  inversion step; subst; assumption.
Qed.

Print Assumptions base_read.
Print Assumptions decoded.
Print Assumptions necessary.
