(** Three one-constructor propositions with the same nonproof field
    P : Prop. Change only whether and how P occurs as a result index.
    These are separate admissions in the empty environment. *)
From Stdlib Require Import List String NArith Arith Bool.
From LeanPort Require Import Syntax Universes Checker Declarations InductiveUtils Inductive.
From Joint Require Import Generated.
Import ListNotations.
Open Scope string_scope.
Set Implicit Arguments.
Unset Strict Implicit.

Inductive shape := Hidden | Direct | Wrapped.

Definition owner := NameNum NameAnon 40%N.
Definition maker := NameNum NameAnon 41%N.
Definition field := NameStr NameAnon "P".
Definition ix := NameStr NameAnon "i".
Definition major := NameStr NameAnon "t".
Definition motiveName := NameStr NameAnon "motive".
Definition fresh := NameNum (NameStr NameAnon "_rocq_elim") 0%N.

Definition prop := ESort LZero.
Definition B := EConst owner [].
Definition C := EConst maker [].
Definition wrap x := EApp (ELam NameAnon BDefault prop (EBVar 0)) x.
Definition indexed s := match s with Hidden => false | _ => true end.
Definition displayed s := match s with Direct => true | _ => false end.
Definition index (s:shape) x := match s with Wrapped => wrap x | _ => x end.
Definition argument s e x := if indexed s then EApp e x else e.
Definition target s x := argument s B (index s x).
Definition with_index s e := if indexed s then EPi ix BDefault prop e else e.
Definition nindices s := if indexed s then 1 else 0.

Definition family s :=
  {| decl_name := owner; decl_params := []; decl_type := with_index s prop;
     decl_hints := HintOpaque; decl_value := None;
     decl_kind_of := DInductive
       {| ind_num_params := 0; ind_num_indices := nindices s;
          ind_all := [owner]; ind_ctors := [maker]; ind_num_nested := 0;
          ind_is_rec := false; ind_is_reflexive := false; ind_is_unsafe := false |} |}.

Definition constructor_at s :=
  {| decl_name := maker; decl_params := []; decl_type := EPi field BDefault prop (target s (EBVar 0));
     decl_hints := HintOpaque; decl_value := None;
     decl_kind_of := DConstructor
       {| ctor_induct := owner; ctor_index := 0; ctor_num_params := 0;
          ctor_num_fields := 1; ctor_is_unsafe := false |} |}.

Definition spec s := Build_ind_spec (family s) [constructor_at s].
Definition generated_level (large:bool) := if large then LParam fresh else LZero.
Definition motive s large := with_index s
  (EPi major BDefault (argument s B (EBVar 0)) (ESort (generated_level large))).
Definition minor s := EPi field BDefault prop
  (EApp (argument s (EBVar 1) (index s (EBVar 0))) (EApp C (EBVar 0))).
Definition recTy s large :=
  EPi motiveName BDefault (motive s large)
    (EPi maker BDefault (minor s)
      (with_index s (EPi major BDefault (argument s B (EBVar 0))
        (EApp (argument s (EBVar (2 + nindices s)) (EBVar 1)) (EBVar 0))))).
Definition branch s large :=
  ELam motiveName BDefault (motive s large)
    (ELam maker BDefault (minor s)
      (ELam field BDefault prop (EApp (EBVar 1) (EBVar 0)))).
Definition recAt s (large:bool) :=
  {| decl_name := rec_name owner; decl_params := if large then [fresh] else [];
     decl_type := recTy s large; decl_value := None; decl_hints := HintOpaque;
     decl_kind_of := DRecursor
       {| rec_all := [owner]; rec_num_params := 0; rec_num_indices := nindices s;
          rec_num_motives := 1; rec_num_minors := 1; rec_k := false; rec_is_unsafe := false;
          rec_rules := [{| rule_ctor := maker; rule_nfields := 1; rule_rhs := branch s large |}] |} |}.

Definition block s := [recAt s (displayed s); constructor_at s; family s].
Definition build n s := derive_inductive n [] [] 0 [spec s].
Definition attempt n s large :=
  admit_inductive n [] [family s] [constructor_at s] [recAt s large].

Theorem generated n s :
  build n s = if Nat.leb 2 n then Accept (block s) else Decline OutOfFuel.
Proof. destruct n as [|[|n]], s; reflexivity. Qed.

Theorem verdict n s large :
  attempt n s large =
    if Nat.leb 2 n then
      if Bool.eqb large (displayed s) then Accept (block s)
      else Reject MalformedDeclaration
    else Decline OutOfFuel.
Proof. destruct n as [|[|n]], s, large; reflexivity. Qed.

Theorem accepted_iff n s large env :
  attempt n s large = Accept env <->
  2 <= n /\ large = displayed s /\ env = block s.
Proof.
  rewrite verdict. destruct (Nat.leb 2 n) eqn:le.
  - apply Nat.leb_le in le. destruct (Bool.eqb large (displayed s)) eqn:q.
    + apply (proj1 (Bool.eqb_true_iff _ _)) in q. split; [injection 1 as <-;auto|intros [_ [_ ->]]; reflexivity].
    + split; [discriminate|]. intros [_ [e _]]. rewrite e, Bool.eqb_reflx in q. discriminate.
  - apply Nat.leb_gt in le. split; [discriminate|]. intros [h _]. exact (False_rect _ (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ le h))).
Qed.

Definition open_field state := ind_fresh state field BDefault prop.
Definition open_index s :=
  if indexed s then
    let '(x,ctx) := ind_fresh initial_ind_state ix BDefault prop in ([x],ctx)
  else ([],initial_ind_state).
Definition checked s := Build_ind_checked (spec s) (fst (open_index s)) LZero.
Definition state s := snd (open_index s).
Definition stats s := Build_ind_stats [] [checked s] [owner] [] LZero false (state s).
Definition prefix s := [constructor_at s;family s].
Definition after s := snd (open_field (state s)).

Theorem checked_headers n s :
  check_inductive_types [spec s] (S (S n)) [] [] [] None initial_ind_state =
    Accept ([checked s], state s) /\
  derived_inductive (stats s) (checked s) = family s /\
  check_all_ctors [checked s] (S (S n)) [family s] [] (stats s) (state s) =
    Accept ([constructor_at s], after s).
Proof. destruct s; repeat split; reflexivity. Qed.

Theorem singleton_gate n s :
  large_elimination (S (S n)) (prefix s) [] (stats s) (after s) = Accept (displayed s) /\
  k_target (S (S n)) (stats s) = Accept false.
Proof. destruct s; split; reflexivity. Qed.

Theorem nonproof n s :
  ind_sort (S (S n)) (prefix s) [] (after s) prop = Accept (LSucc LZero) /\
  level_equiv (S (S n)) (LSucc LZero) LZero = Accept false.
Proof. destruct s; split; reflexivity. Qed.

Definition x := local_expr (fst (open_field (after Direct))).
Definition g := ist_context (snd (open_field (after Direct))).

Theorem beta_index n s :
  whnf (S (S n)) (prefix s) [] g (wrap x) = Accept x /\
  expr_eqb x (wrap x) = false /\ defeq (S (S (S n))) (prefix s) [] g x (wrap x) = Accept true.
Proof. destruct s; repeat split; reflexivity. Qed.

(** Even the complete constructor types compare equal in one and
    the same context. The eligibility test compares opened arguments
    syntactically instead of invoking defeq on them. *)
Theorem convertible_constructors n :
  family Direct = family Wrapped /\
  defeq (5 + n) [family Direct] [] empty_context
    (decl_type (constructor_at Direct)) (decl_type (constructor_at Wrapped)) = Accept true /\
  large_elimination (5 + n) (prefix Direct) [] (stats Direct) (after Direct) = Accept true /\
  large_elimination (5 + n) (prefix Wrapped) [] (stats Wrapped) (after Wrapped) = Accept false.
Proof. repeat split; reflexivity. Qed.

Theorem recursors_forced n s recs env :
  admit_inductive n [] [family s] [constructor_at s] recs = Accept env ->
  2 <= n /\ env = block s.
Proof.
  intro h. destruct (generated_only h) as [d [ds [i [sp [out [e [a [b [c [_ ->]]]]]]]]]].
  injection e as <- <-. cbn [decl_kind_of family] in a. injection a as <-.
  assert (gather_specs [family s] [constructor_at s] = Accept [spec s]) as fixed by reflexivity.
  assert (sp = [spec s]) by congruence. subst sp.
  change (build n s = Accept out) in c. rewrite generated in c.
  destruct (Nat.leb 2 n) eqn:ok; [|discriminate]. injection c as <-.
  rewrite app_nil_r. split; [now apply Nat.leb_le|reflexivity].
Qed.

Print Assumptions generated.
Print Assumptions verdict.
Print Assumptions accepted_iff.
Print Assumptions checked_headers.
Print Assumptions singleton_gate.
Print Assumptions nonproof.
Print Assumptions beta_index.
Print Assumptions convertible_constructors.
Print Assumptions recursors_forced.
