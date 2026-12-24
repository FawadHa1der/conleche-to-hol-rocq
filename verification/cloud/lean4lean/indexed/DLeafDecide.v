(** Decide typability and equality at an unspecified common type by
    a single traversal of each source. This is a small decision
    procedure for the declarative relation on the translated image. *)
From Stdlib Require Import List Arith Bool.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows Universal LabelledProgram PrefixMatchBridge
  PrefixMatchStream BodyChecks DLeafAlgebra DLeafSimple.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition eq_formula (a b:formula) : {a=b}+{a<>b}.
Proof. decide equality. apply Bool.bool_dec. Defined.

Section Labels.
Variable bit : nat -> bool.
Fixpoint synth (G:list tree) (t:tm tree) : option formula :=
  match t with
  | var i => option_map (classify bit) (nth_error G i)
  | lam A b => option_map (arrow (classify bit A)) (synth (A::G) b)
  | app f x =>
      match synth G f, synth G x with
      | Some (arrow A B), Some X => if eq_formula A X then Some B else None
      | _, _ => None
      end
  end.

Lemma computes G t T : typed (compatible bit) G t T ->
  synth G t = Some (classify bit T).
Proof.
  induction 1;cbn [synth classify].
  - now rewrite H.
  - now rewrite IHtyped.
  - rewrite IHtyped1,IHtyped2. cbn [classify].
    destruct (eq_formula _ _);congruence.
  - unfold compatible in H0. now rewrite <-H0.
Qed.

Lemma witness G t A : synth G t = Some A ->
  exists T, typed (compatible bit) G t T /\ classify bit T = A.
Proof.
  revert G A. induction t as [i|a b ih|f jf x jx];intros G A;cbn [synth].
  - destruct (nth_error G i) as [T|] eqn:slot;[|discriminate].
    intro eq. injection eq as <-. exists T. split;[now constructor|reflexivity].
  - destruct (synth (a::G) b) as [B|] eqn:ok;[|discriminate].
    intro eq. injection eq as <-. destruct (ih _ _ ok) as [T [h <-]].
    exists (arr a T). split;[now constructor|reflexivity].
  - destruct (synth G f) as [[d|u|D R]|] eqn:fn;try discriminate.
    destruct (synth G x) as [X|] eqn:arg;[|discriminate].
    destruct (eq_formula D X) as [<-|];[|discriminate].
    intro eq. injection eq as <-.
    destruct (jf _ _ fn) as [[i|l r] [hf e]];[discriminate|].
    injection e as <- <-. destruct (jx _ _ arg) as [T [hx same]].
    exists r. split;[|reflexivity].
    eapply elimT;[exact hf|]. eapply changeT;[exact hx|exact same].
Qed.

Definition compare G t u :=
  match synth G t, synth G u with
  | Some x, Some y => if eq_formula x y then true else false
  | _, _ => false
  end.

Section History.
Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E).
Let wf := VEnvDeclsWF_to_VEnvWF (PrefixMatchBridge.history state).
Let inj := safe state.

Lemma principal G t :
  VExprWF E 0 (telescope bit G) (labelled (tag bit) t) ->
  exists T, typed (compatible bit) G t T.
Proof.
  rewrite (@through_term bit t (tag bit) (fun i => eq_refl)).
  apply (DLeafSimple.recover formed state).
Qed.

Theorem missing G t : synth G t = None <->
  ~ VExprWF E 0 (telescope bit G) (labelled (tag bit) t).
Proof.
  split.
  - intros fail well. destruct (@principal G t well) as [T ok].
    rewrite (computes ok) in fail. discriminate.
  - intro no. destruct (synth G t) as [A|] eqn:e;[|reflexivity].
    destruct (@witness G t _ e) as [T [ok _]]. exfalso. apply no.
    exact (ex_intro _ _ (proj2 (exact_type bit formed state G t T) ok)).
Qed.

Theorem accepted G t T : synth G t = Some (classify bit T) <->
  VHasType E 0 (telescope bit G) (labelled (tag bit) t) (read_tree (tag bit) T).
Proof.
  rewrite (exact_type bit formed state). split;[|apply computes].
  intro ok. destruct (@witness G t _ ok) as [X [h eq]].
  eapply changeT;[exact h|exact eq].
Qed.

Theorem decision G t u : compare G t u = true <->
  VIsDefEqU E 0 (telescope bit G) (labelled (tag bit) t) (labelled (tag bit) u).
Proof.
  unfold compare. split.
  - destruct (synth G t) as [A|] eqn:l;[|discriminate].
    destruct (synth G u) as [B|] eqn:r;[|discriminate].
    destruct (eq_formula A B) as [<-|];[|discriminate].
    intros _. destruct (@witness G t _ l) as [T [_ <-]].
    exists (read_tree (tag bit) T). apply VDF_proofIrrel.
    + rewrite (@through_tree bit T (tag bit) (fun i => eq_refl)). apply (proposition formed state).
    + now apply accepted.
    + now apply accepted.
  - intros [A eq].
    destruct (@principal G t (ex_intro _ _ (VIsDefEq_refl_l eq))) as [T ht].
    pose proof (VIsDefEqU_of_l wf inj (valid bit formed state G) (ex_intro _ _ eq)
      (proj2 (exact_type bit formed state G t T) ht)) as h.
    rewrite (computes ht),(proj2 (accepted G u T) (VIsDefEq_refl_r h)).
    destruct (eq_formula _ _);congruence.
Qed.
End History.
End Labels.

Print Assumptions computes.
Print Assumptions witness.
Print Assumptions principal.
Print Assumptions missing.
Print Assumptions accepted.
Print Assumptions decision.
