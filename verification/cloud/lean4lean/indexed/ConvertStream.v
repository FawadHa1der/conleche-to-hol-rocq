(** A static pass predicts the output obtained if the public admission
    functions accept this stream. It does not run admission, check name
    freshness or inspect recursor proposals. Its success alone is not a
    certificate. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import Generated SingletonBridge PrefixMatch PrefixMatchBridge PrefixMatchStream
  BodyAdmission BodyStream ConvertAdmission.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Stream.
Variable budget : nat.

Definition propose ds a :=
  match a with
  | generated f _ _ => Some (issued f ++ ds)
  | plain _ input => forecast budget ds input
  end.

Fixpoint preflight ds actions :=
  match actions with
  | [] => Some ds
  | a::rest =>
      match propose ds a with
      | Some mid => preflight mid rest
      | None => None
      end
  end.

Lemma one ds tr A a candidate next :
  chunks ds -> certified ds tr A -> propose ds a = Some candidate -> perform ds a = Accept next ->
  next = candidate /\ Extension ds tr next.
Proof.
  intros formed old ready ok. destruct a as [f k recs|k input]; [|exact (plain_step formed old ready ok)].
  injection ready as <-.
  destruct (extend (history old) (safe old) (all_names (proj1 (proj2 (recover old)))) ok)
    as [E [eq _]]. split; [exact eq|].
  exact (@execute_preserves (block_in f k recs) ds tr A next I old ok).
Qed.

Theorem sequence ds tr A actions candidate next :
  chunks ds -> certified ds tr A -> preflight ds actions = Some candidate -> process ds actions = Accept next ->
  next = candidate /\ exists more E, length more = length actions /\
    certified next (more ++ tr) E /\ (chunks ds -> chunks next).
Proof.
  revert ds tr A. induction actions as [|a rest ih]; intros ds tr A formed old ready ok.
  - injection ready as <-. injection ok as <-. split; [reflexivity|]. exists [],A. auto.
  - cbn [preflight] in ready.
    destruct (propose ds a) as [predicted|] eqn:p; [|discriminate].
    apply accepted_bind in ok as [mid [h k]].
    destruct (one formed old p h) as [-> [d [B [step preserve]]]].
    destruct (ih _ _ _ (preserve formed) step ready k) as [eq [tail [E [len [final keep]]]]].
    split; [exact eq|]. exists (tail ++ [d]), E. split.
    + rewrite length_app, len. cbn. apply Nat.add_1_r.
    + rewrite <- app_assoc. exact (conj final (fun x => keep (preserve x))).
Qed.

Theorem accepted actions candidate ds :
  preflight [] actions = Some candidate -> process [] actions = Accept ds ->
  ds = candidate /\ exists tr E, length tr = length actions /\ certified ds tr E /\
    chunks ds /\ rebuild ds = Some E /\ corresponds ds E /\ sound E.
Proof.
  intros ready ok.
  destruct (sequence nil_ok start ready ok) as [eq [tr [E [len [cert form]]]]].
  split; [exact eq|]. exists tr,E. rewrite app_nil_r in cert.
  exact (conj len (conj cert (conj (form nil_ok) (recover cert)))).
Qed.

Theorem batch k ds tr A inputs candidate next :
  chunks ds -> certified ds tr A -> preflight ds (map (plain k) inputs) = Some candidate ->
  check_declarations k ds inputs = Accept next ->
  next = candidate /\ exists more E, length more = length inputs /\
    certified next (more ++ tr) E /\ (chunks ds -> chunks next).
Proof.
  rewrite <- public_batch. intros formed old ready ok.
  pose proof (sequence formed old ready ok) as done. now rewrite length_map in done.
Qed.

End Stream.

Print Assumptions one.
Print Assumptions sequence.
Print Assumptions accepted.
Print Assumptions batch.
