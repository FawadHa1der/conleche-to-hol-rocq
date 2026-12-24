(** The two selector indices of LimitDecl at the executable gate.
    The generated block shares the family and both constructors with
    the declarative example. Its recursor has a different type. *)
From Stdlib Require Import List String Arith Bool.
From LeanPort Require Import Syntax Checker Declarations InductiveUtils Inductive
  SemanticModel EnvDeclTheory.
From Joint Require Import Generated CallReader LimitDecl.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Set Implicit Arguments.
Unset Strict Implicit.

Definition alpha := NameStr NameAnon "u".
Definition u := LParam alpha.
Definition ix := NameStr NameAnon "i".
Definition major := NameStr NameAnon "t".
Definition motiveName := NameStr NameAnon "motive".

Definition eT v :=
  EPi NameAnon BDefault (ESort v) (EPi NameAnon BDefault (EBVar 0)
    (EPi NameAnon BDefault (EBVar 1) (EBVar 2))).
Definition selector v j :=
  ELam NameAnon BDefault (ESort v) (ELam NameAnon BDefault (EBVar 0)
    (ELam NameAnon BDefault (EBVar 1) (EBVar j))).
Definition appB x := EApp (EConst nameB [u]) x.
Definition indB : declaration :=
  {| decl_name := nameB; decl_params := [alpha];
     decl_type := EPi ix BDefault (eT u) (ESort LZero);
     decl_value := None; decl_hints := HintOpaque;
     decl_kind_of := DInductive
       {| ind_num_params := 0; ind_num_indices := 1; ind_all := [nameB];
          ind_ctors := [nameL;nameR]; ind_num_nested := 0;
          ind_is_rec := false; ind_is_reflexive := false; ind_is_unsafe := false |} |}.

Definition ctor n pos j : declaration :=
  {| decl_name := n; decl_params := [alpha];
     decl_type := appB (selector u j); decl_value := None; decl_hints := HintOpaque;
     decl_kind_of := DConstructor
       {| ctor_induct := nameB; ctor_index := pos; ctor_num_params := 0;
          ctor_num_fields := 0; ctor_is_unsafe := false |} |}.
Definition ctorL := ctor nameL 0 1.
Definition ctorR := ctor nameR 1 0.
Definition specB := Build_ind_spec indB [ctorL;ctorR].

Definition over_index t :=
  EPi ix BDefault (eT u) (EPi major BDefault (appB (EBVar 0)) t).
Definition motive v := over_index (ESort v).
Definition atL := EApp (EApp (EBVar 0) (selector u 1)) (EConst nameL [u]).
Definition atR := EApp (EApp (EBVar 1) (selector u 0)) (EConst nameR [u]).
Definition recTy v :=
  EPi motiveName BDefault (motive v) (EPi nameL BDefault atL (EPi nameR BDefault atR
    (over_index (EApp (EApp (EBVar 4) (EBVar 1)) (EBVar 0))))).
Definition branch v j :=
  ELam motiveName BDefault (motive v) (ELam nameL BDefault atL
    (ELam nameR BDefault atR (EBVar j))).
Definition recursor ps ty l r : declaration :=
  {| decl_name := nameF; decl_params := ps; decl_type := ty;
     decl_value := None; decl_hints := HintOpaque;
     decl_kind_of := DRecursor
       {| rec_all := [nameB]; rec_num_params := 0; rec_num_indices := 1;
          rec_num_motives := 1; rec_num_minors := 2; rec_k := false; rec_is_unsafe := false;
          rec_rules := [Build_recursor_rule nameL 0 l; Build_recursor_rule nameR 0 r] |} |}.
Definition recAt ps v := recursor ps (recTy v) (branch v 1) (branch v 0).
Definition small := recAt [alpha] LZero.
Definition block := [small;ctorL;ctorR;indB].
Definition build n := derive_inductive n [] [alpha] 0 [specB].
Definition attempt n recs := admit_inductive n [] [indB] [ctorL;ctorR] recs.

Definition opened := ind_fresh initial_ind_state ix BDefault (eT u).
Definition checked := Build_ind_checked specB [fst opened] LZero.
Definition stats := Build_ind_stats [] [checked] [nameB] [u] LZero false (snd opened).

Theorem checked_headers n :
  check_inductive_types [specB] (S (S n)) [] [alpha] [] None initial_ind_state =
    Accept ([checked], snd opened) /\
  derived_inductive stats checked = indB /\
  check_all_ctors [checked] (S (S n)) [indB] [alpha] stats (snd opened) =
    Accept ([ctorL;ctorR], snd opened).
Proof. repeat split; reflexivity. Qed.

Theorem gate n :
  large_elimination n [ctorL;ctorR;indB] [alpha] stats (snd opened) = Accept false.
Proof. reflexivity. Qed.

Theorem generated n :
  build n = if Nat.leb 2 n then Accept block else Decline OutOfFuel.
Proof. destruct n as [|[|n]]; reflexivity. Qed.

Theorem admitted n :
  attempt n [small] = if Nat.leb 2 n then Accept block else Decline OutOfFuel.
Proof. destruct n as [|[|n]]; reflexivity. Qed.

Theorem recursors_forced n recs ds :
  attempt n recs = Accept ds -> 2 <= n /\ ds = block.
Proof.
  intro h. destruct (generated_only h) as [d [rest [i [sp [out [e [a [b [c [_ ->]]]]]]]]]].
  injection e as <- <-. cbn [decl_kind_of indB] in a. injection a as <-.
  change (Accept [specB] = Accept sp) in b. injection b as <-.
  change (build n = Accept out) in c. rewrite generated in c.
  destruct (Nat.leb 2 n) eqn:ok; [|discriminate]. injection c as <-.
  rewrite app_nil_r. split; [now apply Nat.leb_le|reflexivity].
Qed.

(** Even a proposal that renames the universe variable has just that
    variable, and its type must match the generated small recursor. *)
Theorem submitted_small n recs ds :
  attempt n recs = Accept ds ->
  exists d p, recs = [d] /\ decl_name d = nameF /\ decl_params d = [p] /\
    expr_eqb (subst_levels [p] [u] (decl_type d)) (recTy LZero) = true /\
    verify_rec_metadata d small = Accept tt.
Proof.
  intro h. destruct (recursors_forced h) as [_ ->].
  destruct (generated_only h) as [b [rest [i [sp [out [_ [_ [_ [_ [v e]]]]]]]]]].
  rewrite app_nil_r in e. subst out.
  change (verify_members recs [small] = Accept tt) in v.
  destruct recs as [|d ds]; [discriminate|].
  cbn [verify_members find_decl] in v.
  destruct (name_eqb (decl_name d) (decl_name small)) eqn:nm; [|discriminate].
  apply name_eqb_eq in nm.
  apply accepted_bind in v as [[] [ok tail]]. rewrite nm in tail.
  destruct ds; [|discriminate].
  unfold verify_member_metadata in ok. cbn [small recAt recursor decl_kind_of] in ok.
  destruct (decl_kind_of d) eqn:kind;
    try solve [apply accepted_bind in ok as [[] [_ endstep]]; discriminate].
  pose proof ok as verified. unfold verify_rec_metadata in ok.
  apply accepted_bind in ok as [[] [count ok]].
  apply accepted_bind in ok as [[] [_ ok]].
  apply accepted_bind in ok as [[] [ty _]].
  assert (forall b, require b MalformedDeclaration = Accept tt -> b = true) as yes
    by (intros []; unfold require; congruence).
  apply yes in count. apply andb_true_iff in count as [_ len]. apply yes in ty.
  destruct (decl_params d) as [|p [|q ps]] eqn:params; try discriminate.
  exists d,p. repeat split; [exact nm|exact params|exact ty|exact verified].
Qed.

Definition signature d :=
  option_map (fun ty => Build_VConstVal
    (Build_VConstant (List.length (decl_params d)) ty) (decl_name d))
    (CallReader.read (decl_params d) 0 (decl_type d)).

Theorem project_signatures :
  signature indB = Some bVal /\ signature ctorL = Some lVal /\ signature ctorR = Some rVal.
Proof. repeat split; reflexivity. Qed.

(** Replace the type and branch bodies in the recursor record by the
    curried observer. Keep its two constructor labels and all counters.
    This is a rejected proposal. Its branch bodies have no motive or
    minor binders. The following reader is specific to that format. *)
Definition observer :=
  recursor [alpha] (over_index (eT (LSucc u)))
    (selector (LSucc u) 1) (selector (LSucc u) 0).

Definition read_equation d c r :=
  let ps := decl_params d in
  let us := map LParam ps in
  match decl_type d, decl_type c with
  | EPi _ _ _ (EPi _ _ _ cod), EApp _ i =>
    let lhs := EApp (EApp (EConst (decl_name d) us) i) (EConst (rule_ctor r) us) in
    match CallReader.read ps 0 lhs, CallReader.read ps 0 (rule_rhs r), CallReader.read ps 0 cod with
    | Some l, Some b, Some t => Some (Build_VDefEq (List.length ps) l b t)
    | _, _, _ => None
    end
  | _, _ => None
  end.

Definition project_observer d :=
  match signature indB, signature ctorL, signature ctorR, signature d, decl_kind_of d with
  | Some b, Some l, Some r, Some f, DRecursor info =>
    match rec_rules info with
    | [x;y] =>
      match read_equation d ctorL x, read_equation d ctorR y with
      | Some p, Some q =>
        Some (Build_VInductDecl (vcv_uvars b) (rec_num_params info)
          [Build_VInductiveType b [l;r]] [f] [p;q])
      | _, _ => None
      end
    | _ => None
    end
  | _, _, _, _, _ => None
  end.

Theorem counterfactual_projected :
  project_observer observer = Some LimitDecl.decl /\
  project_observer small = None /\ signature small <> Some fVal.
Proof. split; [reflexivity|]. split; [reflexivity|discriminate]. Qed.

(** Also test larger motives while keeping the generated telescope.
    One uses the successor of the existing universe and one uses a
    second universe parameter. *)
Definition beta := NameStr NameAnon "v".
Definition raised := recAt [alpha] (LSucc u).
Definition polymorphic := recAt [beta;alpha] (LParam beta).
Definition failure n : result environment :=
  if Nat.leb 2 n then Reject MalformedDeclaration else Decline OutOfFuel.

Theorem rejected n :
  attempt n [observer] = failure n /\ attempt n [raised] = failure n /\
  attempt n [polymorphic] = failure n.
Proof. destruct n as [|[|n]]; repeat split; reflexivity. Qed.

Print Assumptions checked_headers.
Print Assumptions gate.
Print Assumptions generated.
Print Assumptions admitted.
Print Assumptions recursors_forced.
Print Assumptions submitted_small.
Print Assumptions project_signatures.
Print Assumptions counterfactual_projected.
Print Assumptions rejected.
