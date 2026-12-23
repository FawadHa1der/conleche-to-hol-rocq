(** The direct-head restriction excludes successful admissions.
    Wrapping the whole result and wrapping a single index trigger
    different behavior at the gate. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations InductiveUtils Inductive.
From Joint Require Import Singleton GateTrace Reopen.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition outer s :=
  {| decl_name := maker; decl_params := [];
     decl_type := EPi field BDefault prop (wrap (target s (EBVar 0)));
     decl_hints := HintOpaque; decl_value := None;
     decl_kind_of := decl_kind_of (constructor_at s) |}.
Definition required_fuel s := if indexed s then 3 else 2.
Definition opened_block s := [recAt s (displayed s); outer s; family s].

Theorem indirect s : ~ exists us, head (decl_type (outer s)) = EConst (decl_name (family s)) us.
Proof. intros [us h]. discriminate. Qed.

Theorem derive_outer n s :
  derive_inductive n [] [] 0 [Build_ind_spec (family s) [outer s]] =
    if required_fuel s <=? n then Accept (opened_block s) else Decline OutOfFuel.
Proof. destruct n as [|[|[|n]]], s; reflexivity. Qed.

Theorem admit_outer n s large :
  admit_inductive n [] [family s] [outer s] [recAt s large] =
    if required_fuel s <=? n then
      if Bool.eqb large (displayed s) then Accept (opened_block s)
      else Reject MalformedDeclaration
    else Decline OutOfFuel.
Proof. destruct n as [|[|[|n]]], s, large; reflexivity. Qed.

Theorem all_outer n s recs env :
  admit_inductive n [] [family s] [outer s] recs = Accept env ->
  required_fuel s <= n /\ env = opened_block s.
Proof.
  intro h. destruct (admit_one h) as [i [out [kind [derive [_ ->]]]]].
  cbn [family decl_kind_of] in kind. injection kind as <-.
  change (derive_inductive n [] [] 0 [Build_ind_spec (family s) [outer s]] = Accept out) in derive.
  rewrite derive_outer in derive. destruct (required_fuel s <=? n) eqn:ok; [|discriminate].
  injection derive as <-. now rewrite app_nil_r, <- Nat.leb_le.
Qed.

Theorem result_vs_index n :
  defeq (7+n) [family Direct] [] empty_context
    (decl_type (outer Direct)) (decl_type (constructor_at Wrapped)) = Accept true /\
  admit_inductive (7+n) [] [family Direct] [outer Direct] [recAt Direct true] =
    Accept (opened_block Direct) /\
  admit_inductive (7+n) [] [family Direct] [constructor_at Wrapped] [recAt Wrapped true] =
    Reject MalformedDeclaration /\
  admit_inductive (7+n) [] [family Direct] [constructor_at Wrapped] [recAt Wrapped false] =
    Accept (block Wrapped).
Proof. repeat split; reflexivity. Qed.

Print Assumptions indirect.
Print Assumptions derive_outer.
Print Assumptions admit_outer.
Print Assumptions all_outer.
Print Assumptions result_vs_index.
