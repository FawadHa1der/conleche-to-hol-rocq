From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import StratClosed Elimination ErasedRank GenericRank Spectrum
  Unbounded CollapseTest Pullback PullTrace TwoBound SparseGraph SparseUniverse
  SparseEval SparseSound SparseCast SparseHistory SparseSpectrum.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
From Joint Require Import PrefixMatchReplay HighObserver.
From Grove Require Import SelectorPull.
From LeanPort Require Import Checker Declarations.
From Joint Require Import Universal PureMoreTrace Generated PrefixMatchRead PrefixMatchBridge.
From Joint Require CallReader LimitGate.
From Grove Require Import SelectorMore.
From Joint Require Import PrefixMatch PrefixMatchAlias MotiveDeclHistory.
From Grove Require Import SelectorPublic.

Definition key := NameAnon.
Definition universe := ESort (LSucc LZero).
Definition argument := ESort LZero.
Definition wrapped := EMData argument.
Definition alias := ELet NameAnon universe argument (EBVar 0) false.

(** Metadata on a type or a let expression in a checked body are
    accepted even in the empty starting environment. *)
Theorem annotation :
  let req := InputAxiom key [] wrapped false in
  let out := [entry assumption key [] wrapped argument] in
  check_declarations 8 [] [req]=Accept out /\ scan out=None /\ rebuild out=None.
Proof. repeat split;reflexivity. Qed.

Theorem lets :
  let req := InputOpaque key [] universe alias false in
  let out := [entry opaque key [] universe alias] in
  check_declarations 8 [] [req]=Accept out /\ scan out=None /\ rebuild out=None.
Proof. repeat split;reflexivity. Qed.

Print Assumptions annotation.
Print Assumptions lets.
