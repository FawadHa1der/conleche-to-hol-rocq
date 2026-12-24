(** Positive comparisons may occur at any step of this stream. Every
    step extends both the executable state and its declarative history. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import SingletonBridge PrefixMatch PrefixMatchBridge
  PrefixMatchAlias PrefixMatchStream BodyAdmission PositiveAdmit.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Prepare.
Variable budget:nat.

Definition forecast k ds s n ps ty e :=
  if ready budget k ds s n ps ty e then Some (entry s n ps ty e :: ds) else None.
Definition one k ds decl :=
  match decl with
  | InputAxiom n ps ty false => forecast k ds assumption n ps ty ty
  | InputDefinition h n ps ty e InputSafe => forecast k ds (definition h) n ps ty e
  | InputTheorem n ps ty e => forecast k ds theorem n ps ty e
  | InputOpaque n ps ty e false => forecast k ds opaque n ps ty e
  | _ => None
  end.

Fixpoint prepare k ds inputs :=
  match inputs with
  | [] => Some ds
  | i::rest => match one k ds i with
               | Some env => prepare k env rest
               | None => None end
  end.

Lemma step k ds tr A s n ps ty e out :
  chunks ds -> certified ds tr A -> forecast k ds s n ps ty e = Some out ->
  admit (S (S k)) ds (submit s n ps ty e) = Accept out /\ Extension ds tr out.
Proof.
  intros formed state. unfold forecast.
  destruct (ready _ _ _ _ _ _ _ _) eqn:h;[|discriminate]. injection 1 as <-.
  exact (PositiveAdmit.extends formed state h).
Qed.

Theorem accepted k ds tr A input out :
  chunks ds -> certified ds tr A -> one k ds input = Some out ->
  admit (S (S k)) ds input = Accept out /\ Extension ds tr out.
Proof.
  intros formed state. destruct input as [n ps ty []|h n ps ty e []|n ps ty e|n ps ty e []|];
    try discriminate.
  - exact (@step k ds tr A assumption n ps ty ty out formed state).
  - exact (@step k ds tr A (definition h) n ps ty e out formed state).
  - exact (@step k ds tr A theorem n ps ty e out formed state).
  - exact (@step k ds tr A opaque n ps ty e out formed state).
Qed.

Theorem batch k ds tr A inputs out :
  chunks ds -> certified ds tr A -> prepare k ds inputs = Some out ->
  check_declarations (S (S k)) ds inputs = Accept out /\
  chunks out /\ exists more E, length more = length inputs /\
  certified out (more ++ tr) E /\ rebuild out = Some E /\ corresponds out E /\ sound E.
Proof.
  revert ds tr A. induction inputs as [|x xs ih];intros ds tr A formed old ready.
  - injection ready as <-. split;[reflexivity|]. split;[exact formed|].
    exists [],A. exact (conj eq_refl (conj old (recover old))).
  - cbn [prepare] in ready.
    destruct (one k ds x) as [mid|] eqn:p; [|discriminate].
    destruct (accepted formed old p) as [h [d [B [next keep]]]].
    destruct (ih mid _ _ (keep formed) next ready)
      as (run & form & tail & E & len & final & rest).
    split;[cbn [check_declarations];now rewrite h|]. split;[exact form|].
    exists (tail ++ [d]),E. rewrite length_app,len,<-app_assoc.
    split; [cbn [length];apply Nat.add_1_r|]. exact (conj final rest).
Qed.

Theorem from_empty k inputs out : prepare k [] inputs = Some out ->
  check_declarations (S (S k)) [] inputs = Accept out /\
  chunks out /\ exists tr E, length tr = length inputs /\
  certified out tr E /\ rebuild out = Some E /\ corresponds out E /\ sound E.
Proof.
  intro h. destruct (batch nil_ok start h) as (run & form & tr & E & len & final & rest).
  rewrite app_nil_r in final. split;[exact run|]. split;[exact form|].
  exists tr,E. exact (conj len (conj final rest)).
Qed.

End Prepare.

Print Assumptions step.
Print Assumptions accepted.
Print Assumptions batch.
Print Assumptions from_empty.
