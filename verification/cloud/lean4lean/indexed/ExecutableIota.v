(** Executable iota for the generated singletons. The reducer locates
    the major premise using the stored number of indices. It obtains
    the field from the constructor, independently of the index argument. *)
From Stdlib Require Import List Arith Bool.
From LeanPort Require Import Syntax Universes EagerPolicy WhnfPolicy Checker
  Declarations InductiveUtils Inductive.
From Joint Require Import Singleton.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition entries env s :=
  find_decl (rec_name owner) env = Some (recAt s (displayed s)) /\
  find_decl maker env = Some (constructor_at s).

Lemma block_entries s : entries (block s) s.
Proof. split; reflexivity. Qed.

Definition levels s (u : level) := if displayed s then [u] else [].
Definition start s us M m i :=
  argument s (EApp (EApp (EConst (rec_name owner) us) M) m) i.
Definition call s us M m i t := EApp (start s us M m i) t.
Definition rhs s us :=
  subst_levels (decl_params (recAt s (displayed s))) us (branch s (displayed s)).

Lemma spine_apps xs e args :
  core_spine (core_apps e xs) args = core_spine e (xs ++ args).
Proof.
  revert e args. induction xs as [|x xs ih]; intros e args; [reflexivity|].
  exact (ih (EApp e x) args).
Qed.

Lemma missing_major env s rec fuel g us M m i :
  entries env s ->
  core_reduce_recursor rec fuel env g (start s us M m i) = Accept None.
Proof.
  intros [f _]. unfold core_reduce_recursor.
  destruct s; cbn [start argument indexed core_spine]; rewrite f; reflexivity.
Qed.

Lemma to_ctor env s rec fuel g t r vs fields :
  entries env s -> whnf_method rec g t = Accept r ->
  core_spine r [] = (EConst maker vs, fields) ->
  core_to_constructor rec fuel env g owner false t = Accept r.
Proof.
  intros [_ c] h sp. unfold core_to_constructor. rewrite h. cbn [bind].
  assert (ok : exists ci, core_constructor env maker = Some ci).
  { unfold core_constructor. rewrite c. eexists. reflexivity. }
  destruct ok as [ci ok]. destruct r; try discriminate.
  - inversion sp; subst. cbn [core_spine fst]. rewrite ok. reflexivity.
  - rewrite sp. cbn [fst]. rewrite ok. reflexivity.
Qed.

(** The exact field and universe arities govern dispatch. Arguments
    beyond the major are reapplied to the generated branch. *)
Theorem dispatch env s rec fuel g us M m i t tail r vs fields :
  entries env s -> whnf_method rec g t = Accept r ->
  core_spine r [] = (EConst maker vs, fields) ->
  core_reduce_recursor rec fuel env g (core_apps (call s us M m i t) tail) =
  if Nat.eqb (length fields) 1 &&
     Nat.eqb (length us) (length (decl_params (recAt s (displayed s))))
  then Accept (Some (core_apps (rhs s us) (M :: m :: fields ++ tail)))
  else Accept None.
Proof.
  intros e h sp. pose proof (to_ctor fuel e h sp) as major.
  destruct e as [f c]. unfold core_reduce_recursor.
  rewrite spine_apps, app_nil_r.
  destruct s; cbn [call start argument indexed core_spine]; rewrite f;
    cbn [recAt decl_kind_of decl_type rec_num_motives rec_num_params rec_num_minors
      rec_num_indices rec_k nindices Nat.add nth_error core_major_induct
      recTy with_index indexed argument B core_spine fst];
    rewrite major; cbn [bind]; rewrite sp;
    unfold core_constructor; rewrite c; cbn [decl_kind_of constructor_at];
    cbn [rec_rules core_find_rule rule_ctor ctor_induct ctor_num_params ctor_num_fields
      rule_nfields Nat.add firstn skipn app decl_params rule_rhs];
    rewrite !name_eqb_refl;
    cbn [rule_nfields Nat.eqb andb]; rewrite andb_true_r;
    destruct (_ && _); reflexivity.
Qed.

Lemma ctor_get env s ps :
  entries env s -> get_constant env ps maker [] = Accept (constructor_at s).
Proof. intros [_ c]. unfold get_constant. rewrite c. reflexivity. Qed.

Lemma first_round step e out :
  step e = Accept (WhnfDone out) ->
  run_whnf_rounds (whnf_round_limit NormalReduction) step e = Accept out.
Proof.
  intro one. destruct (whnf_round_limit NormalReduction) as [|k] eqn:r; [discriminate|].
  cbn [run_whnf_rounds]. rewrite one. reflexivity.
Qed.

Lemma ctor_whnf env s ps n g P :
  entries env s ->
  whnf_method (checker (2+n) env ps) g (EApp C P) = Accept (EApp C P).
Proof.
  intro e. pose proof (ctor_get ps e) as get.
  assert (core : whnf_core_step (checker (S n) env ps) (S n) env ps false g
      (EApp C P) = Accept (EApp C P)).
  { unfold whnf_core_step. cbn [C core_spine].
    change (whnf_core_method (checker (S n) env ps) false g (EConst maker []))
      with (ignored <- get_constant env ps maker [] ;; Accept C).
    rewrite get. cbn [bind].
    unfold core_reduce_quotient, core_reduce_recursor.
    cbn [C core_apps fold_left core_spine]. rewrite (proj2 e). reflexivity. }
  assert (one : whnf_round_step (checker (S n) env ps) (S n) env ps g
      (EApp C P) = Accept (WhnfDone (EApp C P))).
  { unfold whnf_round_step. rewrite core. cbn [bind].
    assert (native : core_reduce_native (EApp C P) = Accept None)
      by (destruct P; reflexivity).
    rewrite native. cbn [bind]. unfold core_reduce_nat, finish_whnf_unfold, core_unfold.
    cbn [C core_spine]. rewrite (proj2 e), get. reflexivity. }
  exact (first_round one).
Qed.

Theorem constructor_iota env s ps n g u M m i P tail :
  entries env s ->
  core_reduce_recursor (checker (2+n) env ps) (2+n) env g
    (core_apps (call s (levels s u) M m i (EApp C P)) tail) =
  Accept (Some (core_apps (rhs s (levels s u)) (M :: m :: P :: tail))).
Proof.
  intro e. rewrite (dispatch (2+n) (levels s u) M m i tail e
    (ctor_whnf ps n g P e) eq_refl). destruct s; reflexivity.
Qed.

Lemma branch_beta s us M m P tail :
  core_beta (rhs s us) (M :: m :: P :: tail) = core_apps (EApp m P) tail.
Proof. destruct s, tail; reflexivity. Qed.

Lemma app_shape e a xs : exists f x, core_apps (EApp e a) xs = EApp f x.
Proof.
  revert e a. induction xs as [|x xs ih]; intros e a.
  - exists e, a. reflexivity.
  - exact (ih (EApp e a) x).
Qed.

Lemma branch_round env s ps n cheap g us M m P tail :
  whnf_core_method (checker (2+n) env ps) cheap g
    (core_apps (rhs s us) (M :: m :: P :: tail)) =
  whnf_core_method (checker (S n) env ps) cheap g (core_apps (EApp m P) tail).
Proof.
  change (whnf_core_step (checker (S n) env ps) (S n) env ps cheap g
      (core_apps (EApp (rhs s us) M) (m :: P :: tail)) =
      whnf_core_method (checker (S n) env ps) cheap g (core_apps (EApp m P) tail)).
  destruct (app_shape (rhs s us) M (m :: P :: tail)) as [f [x h]].
  rewrite h. unfold whnf_core_step. rewrite <- h, spine_apps, app_nil_r.
  rewrite <- (branch_beta s us M m P tail). destruct s; reflexivity.
Qed.

Lemma rec_get env s ps u :
  entries env s -> check_levels ps (levels s u) = Accept tt ->
  get_constant env ps (rec_name owner) (levels s u) = Accept (recAt s (displayed s)).
Proof.
  intros [f _] ok. unfold get_constant. rewrite f.
  destruct s; cbn [recAt decl_params decl_kind_of require displayed levels length Nat.eqb bind]
    in *; rewrite ?ok; reflexivity.
Qed.

(** Two levels of recursive depth are spent on the rule and the batched
    beta step. The remaining evaluation keeps its original context,
    including any arguments beyond the major. *)
Theorem core_iota env s ps n cheap g u M m i P tail :
  entries env s -> check_levels ps (levels s u) = Accept tt ->
  whnf_core_method (checker (3+n) env ps) cheap g
    (core_apps (call s (levels s u) M m i (EApp C P)) tail) =
  whnf_core_method (checker (1+n) env ps) cheap g (core_apps (EApp m P) tail).
Proof.
  intros e ok.
  pose proof (constructor_iota ps n g u M m i P tail e) as step.
  pose proof (rec_get e ok) as get.
  change (whnf_core_step (checker (2+n) env ps) (2+n) env ps cheap g
    (core_apps (call s (levels s u) M m i (EApp C P)) tail) =
    whnf_core_method (checker (1+n) env ps) cheap g (core_apps (EApp m P) tail)).
  destruct (app_shape (start s (levels s u) M m i) (EApp C P) tail) as [f [x h]].
  unfold call. rewrite h. unfold whnf_core_step. rewrite <- h, spine_apps, app_nil_r.
  assert (head : whnf_core_method (checker (2+n) env ps) cheap g
      (EConst (rec_name owner) (levels s u)) =
      Accept (EConst (rec_name owner) (levels s u))).
  { change ((ignored <- get_constant env ps (rec_name owner) (levels s u) ;;
       Accept (EConst (rec_name owner) (levels s u))) =
       Accept (EConst (rec_name owner) (levels s u))). now rewrite get. }
  assert (quot : core_reduce_quotient (checker (2+n) env ps) env g
     (core_apps (call s (levels s u) M m i (EApp C P)) tail) = Accept None).
  { unfold core_reduce_quotient. rewrite spine_apps, app_nil_r.
    destruct s; cbn [call start argument indexed core_spine]; rewrite (proj1 e); reflexivity. }
  destruct s; unfold core_apps, call in quot, step; cbn [start argument indexed fold_left] in quot, step;
    cbn [start argument indexed core_spine]; rewrite head; unfold core_apps; cbn [bind fold_left];
    rewrite quot; cbn [bind]; rewrite step; cbn [bind]; apply branch_round.
Qed.

(** The public WHNF entry point checks support before evaluation.
    Let the minor be any variable with no unfolding. *)
Lemma whnf_neutral env s ps n g u M j i P T :
  entries env s -> check_levels ps (levels s u) = Accept tt ->
  nth_error (bound_context g) j = Some (Build_binding T None) ->
  core_supported env (call s (levels s u) M (EBVar j) i (EApp C P)) = true ->
  whnf (4+n) env ps g (call s (levels s u) M (EBVar j) i (EApp C P)) =
    Accept (EApp (EBVar j) P).
Proof.
  intros e ok slot supp.
  set (redex := call s (levels s u) M (EBVar j) i (EApp C P)).
  assert (head : whnf_core_method (checker (S n) env ps) false g (EBVar j) =
      Accept (EBVar j)).
  { change (whnf_core_step (checker n env ps) n env ps false g (EBVar j) =
      Accept (EBVar j)).
    unfold whnf_core_step. now rewrite slot. }
  assert (core : whnf_core_step (checker (3+n) env ps) (3+n) env ps false g
      redex = Accept (EApp (EBVar j) P)).
  { refine (eq_trans (core_iota (S n) false g M (EBVar j) i P [] e ok) _).
    change (whnf_core_step (checker (S n) env ps) (S n) env ps false g (EApp (EBVar j) P) =
      Accept (EApp (EBVar j) P)).
    unfold whnf_core_step. cbn [core_spine]. now rewrite head. }
  assert (one : whnf_round_step (checker (3+n) env ps) (3+n) env ps g
      redex = Accept (WhnfDone (EApp (EBVar j) P))).
  { unfold whnf_round_step. now rewrite core. }
  unfold whnf. fold redex in supp. rewrite supp.
  exact (first_round one).
Qed.

Definition bottom := EPi NameAnon BDefault prop (EBVar 0).

(** The three binders in the actual generated branch supply M, m and P.
    Direct uses its symbolic universe parameter here. *)
Module OpenRule.
Definition params s := decl_params (recAt s (displayed s)).
Definition locals s :=
  push_binding (push_binding (push_binding empty_context
    (motive s (displayed s)) None) (minor s) None) prop None.
Definition lhs s i :=
  call s (levels s (LParam fresh)) (EBVar 2) (EBVar 1) i (EApp C (EBVar 0)).
Definition redex s := lhs s (index s (EBVar 0)).
Definition reduct := EApp (EBVar 1) (EBVar 0).
Definition output s := EApp (argument s (EBVar 2) (index s (EBVar 0))) (EApp C (EBVar 0)).

Lemma opened_branch s :
  branch s (displayed s) =
  ELam motiveName BDefault (motive s (displayed s))
    (ELam maker BDefault (minor s) (ELam field BDefault prop reduct)).
Proof. reflexivity. Qed.

Theorem whnf_redex n s :
  whnf n (block s) (params s) (locals s) (redex s) =
  if Nat.leb 4 n then Accept reduct else Decline OutOfFuel.
Proof. destruct n as [|[|[|[|n]]]], s; reflexivity. Qed.

Lemma infer_redex n s :
  let infer_here := infer n (block s) (params s) (locals s) in
  let out := if Nat.leb 2 n then Accept (output s) else Decline OutOfFuel in
  infer_here (redex s) = out /\ infer_here reduct = out.
Proof. destruct n as [|[|n]], s; split; reflexivity. Qed.

Lemma check_redex n s :
  let check_here t := check n (block s) (params s) (locals s) t (output s) in
  let out := if Nat.leb 2 n then Accept tt else Decline OutOfFuel in
  check_here (redex s) = out /\ check_here reduct = out.
Proof. destruct n as [|[|n]], s; split; reflexivity. Qed.

Lemma equal_redex n s :
  check_defeq n (block s) (params s) (locals s) (redex s) reduct =
  if Nat.leb (if displayed s then 5 else 3) n then Accept tt else Decline OutOfFuel.
Proof. destruct n as [|[|[|[|[|n]]]]], s; reflexivity. Qed.

(** An unrelated index passes through WHNF, but inference rejects the
    call. Replacing the index by its beta-equivalent spelling succeeds. *)
Theorem mismatch n s :
  indexed s = true ->
  infer n (block s) (params s) (locals s) (lhs s bottom) =
    (if Nat.leb 5 n then Reject TypeMismatch else Decline OutOfFuel) /\
  whnf n (block s) (params s) (locals s) (lhs s bottom) =
    (if Nat.leb 4 n then Accept reduct else Decline OutOfFuel).
Proof. destruct s; [discriminate| |]; intros _; destruct n as [|[|[|[|[|n]]]]]; split; reflexivity. Qed.

Lemma crossed n s :
  indexed s = true ->
  check_defeq n (block s) (params s) (locals s)
    (lhs s (if displayed s then wrap (EBVar 0) else EBVar 0)) reduct =
    (if Nat.leb 5 n then Accept tt else Decline OutOfFuel).
Proof. destruct s; [discriminate| |]; intros _; destruct n as [|[|[|[|[|n]]]]]; reflexivity. Qed.
End OpenRule.

(** Closed instances. In Direct the motive returns Prop at level one
    and the minor returns the field itself. For the two small eliminators
    the motive is an inhabited proposition and the minor a proof of it. *)
Definition direct_test i P :=
  call Direct [LSucc LZero]
    (ELam ix BDefault prop (ELam major BDefault (EApp B (EBVar 0)) prop))
    (ELam field BDefault prop (EBVar 0)) i (EApp C P).
Definition point := ELam NameAnon BDefault bottom (EBVar 0).
Definition truth := EPi NameAnon BDefault bottom bottom.
Definition small_test s P :=
  let e := ELam major BDefault (argument s B (EBVar 0)) truth in
  call s [] (if indexed s then ELam ix BDefault prop e else e)
    (ELam field BDefault prop point) (index s P) (EApp C P).
Definition closed_case s :=
  if displayed s then direct_test bottom bottom else small_test s bottom.
Definition closed_output s := if displayed s then bottom else point.
Definition closed_type s := if displayed s then prop else truth.

(** This equation describes the evaluator even before it is known that
    the index and the field agree. *)
Theorem direct_projection env ps n cheap g i P :
  entries env Direct ->
  whnf_core_method (checker (4+n) env ps) cheap g (direct_test i P) =
    whnf_core_method (checker (1+n) env ps) cheap g P.
Proof.
  intro e. unfold direct_test.
  refine (eq_trans (@core_iota env Direct ps (S n) cheap g (LSucc LZero)
    (ELam ix BDefault prop (ELam major BDefault (EApp B (EBVar 0)) prop))
    (ELam field BDefault prop (EBVar 0)) i P [] e eq_refl) _).
  reflexivity.
Qed.

Theorem closed_whnf s n :
  whnf n (block s) [] empty_context (closed_case s) =
    if Nat.leb 4 n then Accept (closed_output s) else Decline OutOfFuel.
Proof. destruct n as [|[|[|[|n]]]], s; reflexivity. Qed.

Theorem closed_check s n :
  let env := block s in let term := closed_case s in
  let verdict := if Nat.leb 6 n then Accept tt else Decline OutOfFuel in
  check n env [] empty_context term (closed_type s) = verdict /\
  check_defeq n env [] empty_context term (closed_output s) = verdict.
Proof. destruct n as [|[|[|[|[|[|n]]]]]], s; split; reflexivity. Qed.

(** Replace only the explicit index of the closed Direct call.
    [defeq] compares raw expressions. [check_defeq] first checks that
    the terms have compatible types, rejecting the bad application. *)
Theorem wrong_index n :
  let env := block Direct in let bad := direct_test truth bottom in
  whnf n env [] empty_context bad =
    (if Nat.leb 4 n then Accept bottom else Decline OutOfFuel) /\
  defeq n env [] empty_context bad bottom =
    (if Nat.leb 5 n then Accept true else Decline OutOfFuel) /\
  infer n env [] empty_context bad =
    (if Nat.leb 6 n then Reject TypeMismatch else Decline OutOfFuel) /\
  check_defeq n env [] empty_context bad bottom =
    (if Nat.leb 6 n then Reject TypeMismatch else Decline OutOfFuel).
Proof. destruct n as [|[|[|[|[|[|n]]]]]]; repeat split; reflexivity. Qed.

Theorem admitted_iota s k recs env n :
  admit_inductive k [] [family s] [constructor_at s] recs = Accept env ->
  entries env s /\
  whnf (4+n) env (OpenRule.params s) (OpenRule.locals s)
    (OpenRule.redex s) = Accept OpenRule.reduct /\
  check_defeq (6+n) env [] empty_context (closed_case s) (closed_output s) = Accept tt.
Proof.
  intro h. destruct (recursors_forced h) as [_ ->]. split; [apply block_entries|].
  split; [exact (OpenRule.whnf_redex (4+n) s)|exact (proj2 (closed_check s (6+n)))].
Qed.

Print Assumptions block_entries.
Print Assumptions spine_apps.
Print Assumptions missing_major.
Print Assumptions to_ctor.
Print Assumptions dispatch.
Print Assumptions ctor_get.
Print Assumptions first_round.
Print Assumptions ctor_whnf.
Print Assumptions constructor_iota.
Print Assumptions branch_beta.
Print Assumptions app_shape.
Print Assumptions branch_round.
Print Assumptions rec_get.
Print Assumptions core_iota.
Print Assumptions whnf_neutral.
Print Assumptions OpenRule.opened_branch.
Print Assumptions OpenRule.whnf_redex.
Print Assumptions OpenRule.infer_redex.
Print Assumptions OpenRule.check_redex.
Print Assumptions OpenRule.equal_redex.
Print Assumptions OpenRule.mismatch.
Print Assumptions OpenRule.crossed.
Print Assumptions direct_projection.
Print Assumptions closed_whnf.
Print Assumptions closed_check.
Print Assumptions wrong_index.
Print Assumptions admitted_iota.
