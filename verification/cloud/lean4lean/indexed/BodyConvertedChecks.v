(** Three successive unfoldings in the type of an argument. The public
    checker accepts an application and a theorem outside the syntactic
    test of BodyChecks. *)
From Stdlib Require Import List Arith NArith.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import CallReader Singleton LimitDecl LimitGate
  PrefixMatchRead PrefixMatch PrefixMatchBridge PrefixMatchAlias PrefixMatchStream
  BodyCalc BodyTyping BodyAdmission BodyStream BodyChecks BodyOrder BodyConversion.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition n2 := NameNum NameAnon 97%N.
Definition n3 := NameNum NameAnon 98%N.
Definition q := EConst n2 [u].
Definition r := EConst n3 [u].
Definition aliases := [declare n2 [alpha] prop (p u); declare n3 [alpha] prop q].
Definition env := entry (definition HintAbbrev) n3 [alpha] prop q ::
  entry (definition HintAbbrev) n2 [alpha] prop (p u) :: ds.
Definition op := EApp (EConst idname [LZero]) r.
Definition arg := EConst nameL [u].
Definition call := EApp op arg.
Definition claim := InputTheorem BodyChecks.fresh [alpha] r arg.
Definition output := entry theorem BodyChecks.fresh [alpha] r arg :: env.

Theorem extended :
  exists tr A, length tr = 9 /\ certified env tr A /\ chunks env.
Proof.
  destruct checked as (_ & _ & _ & tr & E & len & cert & formed & _).
  destruct (@batch 2 ds tr E aliases env env cert eq_refl eq_refl)
    as [_ [more [A [size [done keep]]]]].
  exists (more ++ tr), A. split; [now rewrite length_app,size,len|].
  exact (conj done (keep formed)).
Qed.

Theorem comparison :
  walk 1 env [alpha] r = q /\ walk 2 env [alpha] r = p u /\
  walk 3 env [alpha] r = pbody /\
  convert env [alpha] pbody r = true /\
  grade expr_eqb env [alpha] [] call = None /\
  infer 4 env [alpha] empty_context call = Decline OutOfFuel /\
  infer 5 env [alpha] empty_context call = Accept r /\
  forecast env claim = None /\ admit 3 env claim = Decline OutOfFuel /\
  admit 4 env claim = Accept output.
Proof. repeat split; reflexivity. Qed.

Theorem converted :
  exists tr A, certified env tr A /\
    (exists F X T, read [alpha] 0 op = Some F /\ read [alpha] 0 arg = Some X /\
      read [alpha] 0 r = Some T /\ VHasType A 1 [] (VApp F X) T) /\
    exists d E, certified output (d::tr) E /\ chunks output.
Proof.
  destruct extended as [tr [A [_ [state formed]]]].
  exists tr,A. split; [exact state|]. split.
  - exact (proj2 (@converted_application env tr A [alpha] formed state 5 op arg
      proofname BDefault r r pbody r eq_refl eq_refl eq_refl eq_refl)).
  - destruct (@converted_entry env tr A [alpha] formed state 4 theorem
      BodyChecks.fresh r arg output pbody eq_refl eq_refl eq_refl eq_refl)
      as [d [E [next keep]]].
    exists d,E. exact (conj next (keep formed)).
Qed.

Theorem wrong_index :
  convert env [alpha] (appB (selector u 0)) r = false /\
  infer 7 env [alpha] empty_context (EApp op (EConst nameR [u])) = Reject TypeMismatch.
Proof. split; reflexivity. Qed.

Print Assumptions extended.
Print Assumptions comparison.
Print Assumptions converted.
Print Assumptions wrong_index.
