(** Type the computed guard before reduction. Its two binders carry
    distinct fibres. Each padding identity has the first fibre as
    its domain, so arbitrary padding here is for the left choice. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import ExecutableIota CallReader ArrowReader PrefixMatchBridge
  PrefixMatchStream BodyChecks Arrows StratChain LabelledProgram
  LimitDecl LimitHistory LimitDependent LimitGate TwinTyped TwinHead TwinStep
  SwitchKey SwitchTyping SwitchControl DecisionPaint DecisionExamples.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition fibre b := VApp (LimitDecl.B SwitchTyping.v) (TwinTyped.tag b SwitchTyping.v).
Definition p i :=
  match i with
  | 0 => SwitchKey.tag_type true
  | 1 => SwitchKey.tag_type false
  | _ => ExecutableIota.bottom
  end.
Definition q i :=
  match i with
  | 0 => fibre true
  | 1 => fibre false
  | _ => strat_bottom
  end.

Lemma readable : reads [] 0 p q.
Proof. intros [|[|i]];reflexivity. Qed.

Definition church b :=
  VApp (VApp (VLam (fibre true) (VLam (fibre false) (VBVar (side b 1 0))))
    (TwinTyped.leaf true SwitchTyping.v)) (TwinTyped.leaf false SwitchTyping.v).

Definition identity := VLam (fibre true) (VBVar 0).
Fixpoint delayed n :=
  match n with
  | 0 => church true
  | S k => VApp identity (delayed k)
  end.

Lemma read_choice b : read [] 0 (test p (choose b)) = Some (church b).
Proof. destruct b;reflexivity. Qed.

Lemma read_delay n : read [] 0 (test p (wait n (choose true))) = Some (delayed n).
Proof.
  induction n as [|n ih];[apply read_choice|].
  change (match read [] 0 (test p (wait n (choose true))) with
          | Some x => Some (VApp identity x)
          | None => None
          end = Some (VApp identity (delayed n))).
  now rewrite ih.
Qed.

Section History.
Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E).
Let base := proj1 (TwinHead.recorded formed state (eq_refl : find_decl nameF ds = Some small)).

Lemma domain G b : VHasType E 0 G (fibre b) (VSort VLZero).
Proof.
  exact (VHasType_app (@family_type E (knowsB base) 0 SwitchTyping.v I G)
    (SwitchTyping.index state 0 G b)).
Qed.

Lemma typed_choice b : VHasType E 0 [] (church b) (fibre b).
Proof.
  pose proof (domain [] true) as A.
  pose proof (domain [fibre true] false) as B.
  pose proof (@TwinTyped.constructor_type E base 0 [] true SwitchTyping.v I) as a.
  pose proof (@TwinTyped.constructor_type E base 0 [] false SwitchTyping.v I) as c.
  assert (select : VHasType E 0 [fibre false; fibre true] (VBVar (side b 1 0)) (fibre b)).
  { destruct b.
    - exact (@VDF_bvar E 0 _ _ _ (VLookupSucc (fibre false) (VLookupZero (fibre true) []))).
    - exact (@VDF_bvar E 0 _ _ _ (VLookupZero (fibre false) [fibre true])). }
  pose proof (VHasType_app (VHasType_lam A (VHasType_lam B select)) a) as first.
  destruct b;exact (VHasType_app first c).
Qed.

Lemma typed_delay n : VHasType E 0 [] (delayed n) (fibre true).
Proof.
  induction n as [|n ih];[apply typed_choice|].
  exact (VHasType_app (VHasType_lam (domain [] true)
    (@VDF_bvar E 0 _ _ _ (VLookupZero (fibre true) []))) ih).
Qed.

Theorem ballot b :
  exists X, read [] 0 (test p (choose b)) = Some X /\ VHasType E 0 [] X (fibre b).
Proof. exists (church b). split;[apply read_choice|apply typed_choice]. Qed.

Theorem padded n :
  exists X, read [] 0 (test p (wait n (choose true))) = Some X /\
    VHasType E 0 [] X (fibre true).
Proof. exists (delayed n). split;[apply read_delay|apply typed_delay]. Qed.
End History.

Print Assumptions readable.
Print Assumptions read_choice.
Print Assumptions read_delay.
Print Assumptions domain.
Print Assumptions typed_choice.
Print Assumptions typed_delay.
Print Assumptions ballot.
Print Assumptions padded.
