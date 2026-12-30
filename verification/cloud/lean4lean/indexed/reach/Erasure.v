(** The same failure can be confined to a discarded argument of a proof
    of the identity theorem. Its statement and its beta reduct are valid.
    A declaration stores the unreduced proof, which has no type. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas StrongTyping EnvDeclTheory.
From Joint Require Import PrefixMatchRead PrefixMatchAlias MotiveDeclHistory
  CallReader.
From Grove Require SelectorLocal.
From FibreCheck Require Origin.
From Reach Require Import Probe Positive Read.
From Reach Require Header Retract Batch.
From Joint Require Singleton.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition pi := EPi NameAnon BDefault.
Definition lam := ELam NameAnon BDefault.
Definition theorem_type := pi Singleton.prop (pi (EBVar 0) (EBVar 1)).
Definition reduct := lam Singleton.prop (lam (EBVar 0) (EBVar 0)).
Definition body := EApp (lam (pi Header.type1 Header.type1) reduct) (lam Header.type1 (EBVar 0)).
Definition claim := VForallE prop (VForallE (VBVar 0) (VBVar 1)).
Definition normal := VLam prop (VLam (VBVar 0) (VBVar 0)).
Definition proof_term := VApp (VLam (VForallE Header.ty Header.ty) normal) (VLam Header.ty (VBVar 0)).

Theorem public :
  read [] 0 theorem_type = Some claim /\ read [] 0 body = Some proof_term /\
  infer 16 base [] empty_context body = Accept theorem_type /\
  whnf 16 base [] empty_context body = Accept reduct.
Proof. repeat split; reflexivity. Qed.

Theorem genuine :
  VHasType model 0 [] claim prop /\ VHasType model 0 [] normal claim.
Proof.
  pose proof (VHasType_sort model 0 [] VLZero I) as a.
  pose proof (@VDF_bvar model 0 _ _ _ (VLookupZero prop [])) as b.
  split.
  - eapply VDF_defeqDF; [|exact (VHasType_forallE a (VHasType_forallE b
      (@VDF_bvar model 0 _ _ _ (VLookupSucc (VBVar 0) (VLookupZero prop []))))) ].
    apply VDF_sortDF; [cbn; tauto|exact I|intro; reflexivity].
  - exact (VHasType_lam a (VHasType_lam b (VDF_bvar (VLookupZero (VBVar 0) [prop])))).
Qed.

Theorem ill_typed : ~VExprWF model 0 [] proof_term.
Proof.
  intros [T h].
  destruct (@VHasType_app_inv model 0 [] _ _ T Retract.wf I h) as (A&D&_&bad).
  exact (Header.invalid (proj1 (@VHasType_lam_inv model 0 [] _ _ _ Retract.wf I bad))).
Qed.

Definition row s := entry s NameAnon [] theorem_type body.
Definition req s := submit s NameAnon [] theorem_type body.
Definition decl s := result_decl s (semantic NameAnon 0 claim proof_term).
Definition stored s := s = theorem \/ s = opaque \/ exists hints, s = definition hints.

Lemma run s : stored s ->
  admit 16 base (req s) = Accept (row s :: base) /\ read_plain (row s) = Some (decl s).
Proof. intros [->|[->|[h ->]]]; split; reflexivity. Qed.

Theorem rejected_history s : stored s ->
  check_declarations 16 base [req s] = Accept (row s :: base) /\
  Origin.reachable (row s :: base) /\
  scan (row s :: base) = Some (decl s :: trace) /\
  ~SelectorLocal.obligation model (decl s) /\ ~realizable (row s :: base).
Proof.
  intro k. destruct (run k) as [go parsed].
  destruct (Batch.singleton go) as [wd accepted].
  assert (no : ~SelectorLocal.obligation model (decl s)).
  { intros h. apply ill_typed. exists claim. destruct k as [->|[->|[hint ->]]]; exact h. }
  split; [exact accepted|]. split; [exact (Origin.ordinary reachable_base accepted)|].
  split; [cbn [scan]; now rewrite wd,parsed,(proj1 base_read)|].
  exact (conj no (fun ok => no (proj2 (Batch.extension (proj1 base_read) Positive.history go parsed) ok))).
Qed.

Theorem positive_control :
  check_declarations 16 base [InputTheorem NameAnon [] theorem_type reduct] =
    Accept (entry theorem NameAnon [] theorem_type reduct::base) /\
  realizable (entry theorem NameAnon [] theorem_type reduct::base).
Proof.
  split; [reflexivity|].
  apply (proj1 (@Batch.extension 16 base trace model
    (InputTheorem NameAnon [] theorem_type reduct) (entry theorem NameAnon [] theorem_type reduct)
    (VDDef (semantic NameAnon 0 claim normal)) (proj1 base_read) Positive.history eq_refl eq_refl)).
  exact (proj2 genuine).
Qed.

Print Assumptions public.
Print Assumptions genuine.
Print Assumptions ill_typed.
Print Assumptions run.
Print Assumptions rejected_history.
Print Assumptions positive_control.
