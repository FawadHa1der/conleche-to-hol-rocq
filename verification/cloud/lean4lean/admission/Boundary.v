(** For the two-branch fixture the actual executable has a stricter
    comparison than semantic safety. The recursor must agree with
    generated metadata, even when level expressions are equivalent. *)
From Stdlib Require Import List Bool Arith.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  EnvDeclTheory PatternConfluence Inductive.
From Joint Require Import Elimination EliminationExact ErasedRank Universal
  SafeBeta Escape Fixture Fuel Project.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition attempt n ps u :=
  admit_inductive n [] [indB] [ctorL;ctorR] [proposal ps u].

Theorem verdict n ps u :
  attempt n ps u =
    match n with
    | 0 => Decline OutOfFuel
    | S _ =>
      match ps, u with
      | [], LZero => Accept (block [] LZero)
      | _, _ => Reject MalformedDeclaration
      end
    end.
Proof.
  destruct n; [reflexivity|]. destruct ps as [|p ps].
  - destruct u; reflexivity.
  - change (bind (bind (verify_rec_metadata (proposal (p::ps) u) (recAt LZero))
      (fun _ => Accept tt)) (fun _ => Accept (block [] LZero)) = Reject MalformedDeclaration).
    unfold verify_rec_metadata. cbn [decl_params proposal recAt length Nat.eqb].
    rewrite andb_false_r. reflexivity.
Qed.

Theorem accepted_exact n ps u ds :
  attempt n ps u = Accept ds <->
  0 < n /\ ps = [] /\ u = LZero /\ ds = block [] LZero.
Proof.
  rewrite verdict. destruct n as [|n]; [split; [discriminate|intros [h _]; inversion h]|].
  destruct ps, u; split; try discriminate; try (intros [_ [? [? _]]]; discriminate).
  - injection 1 as <-. split; [apply Nat.lt_0_succ|auto].
  - intros [_ [_ [_ ->]]]. reflexivity.
Qed.

Theorem accepted_safe n ps u ds :
  attempt n ps u = Accept ds ->
  exists d E, project ds = Some d /\ VEnvDeclsWF [VDInduct d] E /\
    DefEqInjectivity E /\ ParallelSound E /\ ~ universal_programs E.
Proof.
  rewrite accepted_exact. intros [_ [-> [-> ->]]].
  destruct (exists_addInduct (@Elim.declaration_wf 0 VLZero I)) as [E add].
  pose proof (@Elim.step 0 VLZero E I add) as hist.
  pose proof (proj2 (@elimination_exact E 0 VLZero I add) (vlevel_equiv_refl _)) as inj.
  exists (Elim.decl 0 VLZero), E. split; [reflexivity|].
  split; [exact hist|]. split; [exact inj|]. split.
  - exact (@safe_beta E (VEnvDeclsWF_to_VEnvWF hist) inj).
  - intro all. pose proof (proj1 (@universal_exact E 0 VLZero I add) all). discriminate.
Qed.

(** No choice of fuel can insert a motive which makes every source
    program typable through this executable interface. *)
Theorem universal_rejected n ps u v E :
  vlevel_of_level ps u = Some v ->
  venv_add_induct venv_empty (Elim.decl (length ps) v) = Some E ->
  universal_programs E ->
  attempt (S n) ps u = Reject MalformedDeclaration.
Proof.
  intros ok add all.
  pose proof (proj1 (universal_exact (@vlevel_of_level_wf ps u v ok) add) all) as bad.
  rewrite verdict. destruct ps, u; try reflexivity. inversion ok; subst. discriminate.
Qed.

(** Even a well-scoped monomorphic zero-equivalent target can fail the
    syntactic metadata check. *)
Theorem strict_comparison n :
  let u := LIMax (LSucc LZero) LZero in
  let v := VLIMax (VLSucc VLZero) VLZero in
  attempt (S n) [] u = Reject MalformedDeclaration /\
  project (block [] u) = Some (Elim.decl 0 v) /\
  exists E, VEnvDeclsWF [VDInduct (Elim.decl 0 v)] E /\ DefEqInjectivity E.
Proof.
  intros u v. split; [reflexivity|]. split; [reflexivity|].
  destruct (@elimination_family 0 v (conj I I)) as [E [hist good]].
  exists E. exact (conj hist (proj2 good (fun _ => eq_refl))).
Qed.

Theorem first_positive n :
  attempt (S n) [] (LSucc LZero) = Reject MalformedDeclaration /\
  project (block [] (LSucc LZero)) = Some (Elim.decl 0 (VLSucc VLZero)) /\
  exists E, VEnvDeclsWF [VDInduct (Elim.decl 0 (VLSucc VLZero))] E /\
    universal_programs E /\ ~ DefEqInjectivity E.
Proof.
  split; [reflexivity|]. split; [reflexivity|].
  destruct (exists_addInduct (@Elim.declaration_wf 0 (VLSucc VLZero) I)) as [E add].
  exists E. split; [exact (@Elim.step 0 (VLSucc VLZero) E I add)|]. split.
  - exact (proj2 (@universal_exact E 0 (VLSucc VLZero) I add) eq_refl).
  - intro inj.
    pose proof (proj2 (@safe_target_exact E 0 (VLSucc VLZero) I add) inj). discriminate.
Qed.

Print Assumptions verdict.
Print Assumptions accepted_exact.
Print Assumptions accepted_safe.
Print Assumptions universal_rejected.
Print Assumptions strict_comparison.
Print Assumptions first_positive.
