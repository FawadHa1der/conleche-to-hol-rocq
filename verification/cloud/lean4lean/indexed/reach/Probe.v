(** Change only the family sort in Singleton.Hidden. The checker now
    generates a large recursor. All submitted terms are projection-free. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Checker Declarations Inductive.
From Joint Require Import Singleton PrefixMatchAlias.
From FibreCheck Require Import Origin.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition one := LSucc LZero.
Definition two := LSucc one.
Definition three := LSucc two.
Definition four := LSucc three.
Definition family1 := Build_declaration owner [] (ESort one) None
  (decl_kind_of (family Hidden)) HintOpaque.
Definition ctor := constructor_at Hidden.
Definition recd := recAt Hidden true.
Definition base := [recd;ctor;family1].
Definition motive1 := ELam NameAnon BDefault B (ESort three).
Definition minor1 := ELam NameAnon BDefault prop (ESort two).
Definition at_major t := EApp (EApp (EApp (EConst (rec_name owner) [four]) motive1) minor1) t.
Definition target1 := EPi NameAnon BDefault B (at_major (EBVar 0)).
Definition value1 := ELam NameAnon BDefault B (ESort one).
Definition request := InputOpaque NameAnon [] target1 value1 false.
Definition output := entry opaque NameAnon [] target1 value1 :: base.
Definition ctx := push_binding empty_context B None.

Theorem generated :
  admit_inductive 8 [] [family1] [ctor] [recd] = Accept base.
Proof. reflexivity. Qed.

Theorem expanded :
  core_to_constructor (checker 8 base []) 8 base ctx owner false (EBVar 0) =
    Accept (EApp C (EProj owner 0 (EBVar 0))) /\
  whnf 8 base [] ctx (at_major (EBVar 0)) = Accept (ESort two).
Proof. split; reflexivity. Qed.

Theorem typed :
  infer 12 base [] empty_context value1 =
    Accept (EPi NameAnon BDefault B (ESort two)) /\
  check 12 base [] empty_context value1 target1 = Accept tt.
Proof. split; reflexivity. Qed.

Theorem accepted : check_declarations 12 base [request] = Accept output.
Proof. reflexivity. Qed.

Theorem reachable_base : reachable base.
Proof. exact (Origin.inductive initial generated). Qed.

Theorem reachable_output : reachable output.
Proof. exact (Origin.ordinary reachable_base accepted). Qed.

Print Assumptions generated.
Print Assumptions expanded.
Print Assumptions typed.
Print Assumptions accepted.
Print Assumptions reachable_base.
Print Assumptions reachable_output.
