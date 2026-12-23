(** A non-primitive inductive proposition with exactly two nullary
    constructors. These names for B, L, R agree with the declarative
    example. The executable generator chooses the recursor's own name. *)
From Stdlib Require Import List String NArith.
From LeanPort Require Import Syntax Declarations InductiveUtils Inductive.
Import ListNotations.
Open Scope string_scope.

Definition nameB := NameNum NameAnon 0%N.
Definition nameL := NameNum NameAnon 1%N.
Definition nameR := NameNum NameAnon 2%N.
Definition nameF := rec_name nameB.
Definition B := EConst nameB [].
Definition L := EConst nameL [].
Definition R := EConst nameR [].

Definition indB : declaration :=
  {| decl_hints := HintOpaque; decl_name := nameB;
     decl_params := []; decl_type := ESort LZero; decl_value := None;
     decl_kind_of := DInductive
       {| ind_num_params := 0; ind_num_indices := 0;
          ind_all := [nameB]; ind_ctors := [nameL;nameR]; ind_num_nested := 0;
          ind_is_rec := false; ind_is_reflexive := false; ind_is_unsafe := false |} |}.

Definition ctor n i : declaration :=
  {| decl_hints := HintOpaque; decl_name := n;
     decl_params := []; decl_type := B; decl_value := None;
     decl_kind_of := DConstructor
       {| ctor_induct := nameB; ctor_index := i; ctor_num_params := 0;
          ctor_num_fields := 0; ctor_is_unsafe := false |} |}.
Definition ctorL := ctor nameL 0.
Definition ctorR := ctor nameR 1.
Definition specB := {| spec_decl := indB; spec_ctors := [ctorL;ctorR] |}.

(** The following expected result is independent of derive_inductive.
    Expose both the generated type and both rule right-hand sides,
    including the binder names and the branch offsets. *)
Definition major := NameStr NameAnon "t".
Definition predName := NameStr NameAnon "motive".
Definition motive v := EPi major BDefault B (ESort v).
Definition atL := EApp (EBVar 0) L.
Definition atR := EApp (EBVar 1) R.
Definition recTy v :=
  EPi predName BDefault (motive v)
    (EPi nameL BDefault atL
      (EPi nameR BDefault atR
        (EPi major BDefault B (EApp (EBVar 3) (EBVar 0))))).

Definition rhs v i :=
  ELam predName BDefault (motive v)
    (ELam nameL BDefault atL (ELam nameR BDefault atR (EBVar i))).
Definition recAt (v:level) : declaration :=
  {| decl_hints := HintOpaque; decl_name := nameF;
     decl_params := []; decl_type := recTy v; decl_value := None;
     decl_kind_of := DRecursor
       {| rec_all := [nameB]; rec_num_params := 0; rec_num_indices := 0;
          rec_num_motives := 1; rec_num_minors := 2; rec_k := false;
          rec_is_unsafe := false;
          rec_rules := [
            {| rule_ctor := nameL; rule_nfields := 0; rule_rhs := rhs v 1 |};
            {| rule_ctor := nameR; rule_nfields := 0; rule_rhs := rhs v 0 |}] |} |}.

Definition fuel := 16.

Theorem nonprimitive_B : check_primitive_inductive [] 0 [specB] = false.
Proof. reflexivity. Qed.

Theorem derived_B :
  derive_inductive fuel [] [] 0 [specB] = Accept [recAt LZero; ctorL; ctorR; indB].
Proof. vm_compute. reflexivity. Qed.

Theorem admitted_B :
  admit_inductive fuel [] [indB] [ctorL;ctorR] [recAt LZero] =
    Accept [recAt LZero; ctorL; ctorR; indB].
Proof. vm_compute. reflexivity. Qed.

Print Assumptions nonprimitive_B.
Print Assumptions derived_B.
Print Assumptions admitted_B.
