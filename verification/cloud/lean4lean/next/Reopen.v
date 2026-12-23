(** Rechecking a constructor result when the telescope is reopened.
    The restriction is on the raw head after stripping Pi binders.
    Domains, index expressions and the number of fields are arbitrary. *)
From Stdlib Require Import List Arith Lia Bool NArith.
From LeanPort Require Import Syntax Universes EagerPolicy WhnfPolicy Checker Declarations
  InductiveUtils Inductive.
From Joint Require Import IndexGate.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint head e :=
  match e with EPi _ _ _ b => head b | _ => fst (split_app e) end.
Definition ind_head env n := exists d data,
  find_decl n env = Some d /\ decl_kind_of d = DInductive data.

Lemma spine_rebuild e args h xs :
  core_spine e args = (h,xs) -> core_apps h xs = core_apps e args.
Proof.
  revert args. induction e; intros args p; try solve [injection p as <- <-; reflexivity].
  exact (IHe1 _ p).
Qed.

Lemma spine_sub e args n us vs i x :
  core_spine e args = (EConst n us,vs) ->
  core_spine (subst i x e) (map (subst i x) args) = (EConst n us,map (subst i x) vs).
Proof.
  revert args. induction e; intros args p; try discriminate.
  - injection p as <- <- <-. reflexivity.
  - exact (IHe1 _ p).
Qed.

Lemma head_sub e n us i x :
  head e = EConst n us -> head (subst i x e) = EConst n us.
Proof.
  induction e in i |- *; try discriminate; intros h.
  - exact h.
  - change (fst (core_spine (EApp e1 e2) []) = EConst n us) in h.
    change (fst (core_spine (subst i x (EApp e1 e2)) []) = EConst n us).
    destruct (core_spine (EApp e1 e2) []) as [op xs] eqn:s.
    cbn in h. subst op. exact (f_equal fst (@spine_sub _ _ _ _ _ i x s)).
  - exact (IHe2 (S i) h).
Qed.

Section Rigidity.
Context {env:environment} {n:name} {us:list level}
  (z : name_eqb n core_zero_name = false)
  (succ : name_eqb n core_succ_name = false) (ind : ind_head env n).

Lemma core_const fuel ps g e r args :
  core_spine e [] = (EConst n us,args) ->
  whnf_core_method (checker (S fuel) env ps) false g e = Accept r -> r = e.
Proof.
  intros shape.
  change (whnf_core_step (checker fuel env ps) fuel env ps false g e = Accept r -> r = e).
  destruct e; try discriminate.
  - cbn [whnf_core_step]. destruct (get_constant env ps n0 l); cbn [bind]; congruence.
  - unfold whnf_core_step. rewrite shape.
    assert (ident : core_apps (EConst n us) args = EApp e1 e2)
      by exact (spine_rebuild shape).
    destruct fuel as [|fuel]; [discriminate|].
    change (whnf_core_method (checker (S fuel) env ps) false g (EConst n us))
      with (ignored <- get_constant env ps n us ;; Accept (EConst n us)).
    destruct (get_constant env ps n us); try discriminate. cbn [bind].
    rewrite ident. unfold core_reduce_quotient, core_reduce_recursor.
    destruct ind as [dc [j [look kind]]]. rewrite shape, look, kind.
    cbn [bind]. congruence.
Qed.

Lemma rigid_round fuel ps g e r args :
  core_spine e [] = (EConst n us,args) ->
  whnf_round_step (checker fuel env ps) fuel env ps g e = Accept r ->
  r = WhnfDone e.
Proof.
  intros shape. unfold whnf_round_step.
  destruct (whnf_core_step (checker fuel env ps) fuel env ps false g e) as [y| |] eqn:h;
    try discriminate.
  pose proof (@core_const fuel ps g e y args shape h) as hy. subst y.
  destruct ind as [d [j [look kind]]].
  assert (nat_hook : core_reduce_nat (checker fuel env ps) fuel env g e = Accept None).
  { unfold core_reduce_nat. rewrite shape.
    destruct us, args as [|a [|b [|c tail]]]; try reflexivity;
      rewrite ?succ, look, kind; reflexivity. }
  assert (finish : forall v, finish_whnf_unfold env ps e = Accept v -> v = WhnfDone e).
  { intro v. unfold finish_whnf_unfold, core_unfold, get_constant. rewrite shape, look, kind.
    destruct (require _ _); try discriminate. cbn [bind].
    destruct (check_levels ps us); cbn [bind]; try discriminate. rewrite kind. cbn [bind]. congruence. }
  cbn [bind].
  destruct e; try discriminate.
  - injection shape as <- <- <-. rewrite z. apply finish.
  - rewrite nat_hook. cbn [bind]. destruct e1; try apply finish.
    destruct l; try apply finish. destruct e2; try apply finish.
    cbn [core_reduce_native]. destruct (_ || _); [discriminate|apply finish].
Qed.
End Rigidity.

Lemma whnf_raw env n us fuel ps g e e' :
  name_eqb n core_zero_name = false -> name_eqb n core_succ_name = false ->
  ind_head env n -> head e = EConst n us ->
  whnf fuel env ps g e = Accept e' -> e' = e.
Proof.
  intros z succ ind h.
  destruct fuel as [|fuel]; [discriminate|]. unfold whnf.
  destruct (core_supported env e); [|discriminate].
  change (whnf_loop (whnf_round_limit NormalReduction)
      (checker fuel env ps) fuel env ps g e = Accept e' -> e' = e).
  generalize (whnf_round_limit NormalReduction). intros [|k]; [discriminate|].
  unfold whnf_loop. cbn [run_whnf_rounds].
  destruct (whnf_round_step (checker fuel env ps) fuel env ps g e) as [v| |] eqn:q;
    try discriminate.
  assert (v = WhnfDone e).
  { destruct e; try discriminate.
    - injection h as <- <-. exact (@rigid_round env n0 l z succ ind fuel ps g (EConst n0 l) v [] eq_refl q).
    - change (fst (core_spine (EApp e1 e2) []) = EConst n us) in h.
      destruct (core_spine (EApp e1 e2) []) as [op args] eqn:s.
      cbn in h. subst op. exact (rigid_round z succ ind s q).
    - injection q. auto. }
  subst v. cbn [bind]. congruence.
Qed.

Fixpoint raw_apply (xs:list ind_local) e :=
  match xs, e with
  | x::ys, EPi _ _ _ b => raw_apply ys (instantiate b (local_expr x))
  | _, _ => e
  end.

Lemma raw_parameters params env n us fuel ps s e ty :
  name_eqb n core_zero_name = false -> name_eqb n core_succ_name = false ->
  ind_head env n -> head e = EConst n us ->
  apply_parameters params fuel env ps s e = Accept ty ->
  ty = raw_apply params e /\ head ty = EConst n us.
Proof.
  intros z succ ind. induction params as [|p xs ih] in e |- *; intros h a.
  - injection a as <-. now split.
  - cbn [apply_parameters] in a.
    destruct (whnf fuel env ps (ist_context s) e) as [y| |] eqn:q; try discriminate.
    pose proof (whnf_raw z succ ind h q) as eq. subst y.
    destruct e; try discriminate. cbn [bind] in a.
    destruct (defeq fuel env ps (ist_context s) e1 (il_type p)) as [[]| |]; try discriminate.
    apply ih; [apply head_sub; exact h|exact a].
Qed.

(** Erase only free variables other than the parameters. The dummy
    expression is internal to the proof. It is never submitted to
    the checker. *)
Definition dummy := EMVar NameAnon.
Section Erase.
Variable params : list ind_local.
Fixpoint scrub e :=
  match e with
  | EFVar _ => if existsb (expr_eqb e) (local_exprs params) then e else dummy
  | EApp f a => EApp (scrub f) (scrub a)
  | ELam n bi a b => ELam n bi (scrub a) (scrub b)
  | EPi n bi a b => EPi n bi (scrub a) (scrub b)
  | ELet n a v b nd => ELet n (scrub a) (scrub v) (scrub b) nd
  | EProj n i a => EProj n i (scrub a)
  | EMData a => EMData (scrub a)
  | _ => e
  end.

Lemma scrub_fresh base pend k : numbered base params pend ->
  ist_next pend <= k -> scrub (marker k) = dummy.
Proof.
  intros [h e] le. cbn [marker scrub]. rewrite h.
  destruct (existsb _ _) eqn:yes; [|reflexivity]. exfalso.
  apply existsb_exists in yes as [x [m q]]. apply in_map_iff in m as [j [<- m]].
  assert (k = j).
  { apply marker_inj. unfold marker. f_equal. now apply name_eqb_eq. }
  apply in_seq in m. lia.
Qed.

Lemma scrub_sub e i n : scrub (EFVar n) = dummy ->
  scrub (subst i (EFVar n) e) = subst i dummy (scrub e).
Proof.
  intro f. induction e in i |- *; cbn [subst scrub]; try reflexivity.
  - destruct (_ =? _); [destruct i; exact f|reflexivity].
  - destruct (existsb _ _); reflexivity.
  - now rewrite IHe1, IHe2.
  - now rewrite IHe1, IHe2.
  - now rewrite IHe1, IHe2.
  - now rewrite IHe1, IHe2, IHe3.
  - now rewrite IHe.
  - now rewrite IHe.
Qed.

Lemma scrub_has names e :
  has_inductive names (scrub e) = has_inductive names e.
Proof.
  induction e; cbn [scrub has_inductive]; try congruence.
  destruct (existsb _ _); reflexivity.
Qed.

Lemma scrub_arg e p : In p params ->
  expr_eqb (scrub e) (local_expr p) = expr_eqb e (local_expr p).
Proof.
  intro m. destruct e; try reflexivity. cbn [scrub].
  destruct (existsb _ _) eqn:q; [reflexivity|].
  destruct (expr_eqb (EFVar n) (local_expr p)) eqn:b; [|reflexivity]. exfalso.
  assert (yes : existsb (expr_eqb (EFVar n)) (local_exprs params) = true).
  { apply existsb_exists. exists (local_expr p). split; [now apply in_map|assumption]. }
  congruence.
Qed.

Lemma scrub_list ps args : incl ps params ->
  list_eqb expr_eqb (map scrub args) (local_exprs ps) =
  list_eqb expr_eqb args (local_exprs ps).
Proof.
  induction ps as [|x xs ih] in args |- *; intros m; destruct args; try reflexivity.
  change (expr_eqb (scrub e) (local_expr x) && list_eqb expr_eqb (map scrub args) (local_exprs xs) =
    expr_eqb e (local_expr x) && list_eqb expr_eqb args (local_exprs xs)).
  rewrite scrub_arg, ih; [reflexivity|intros y h; apply m; now right|apply m; now left].
Qed.

Lemma scrub_exists names args :
  existsb (has_inductive names) (map scrub args) = existsb (has_inductive names) args.
Proof. induction args; [reflexivity|]. cbn. now rewrite scrub_has, IHargs. Qed.

Lemma scrub_head e n us : expr_eqb (scrub e) (EConst n us) = expr_eqb e (EConst n us).
Proof. destruct e; try reflexivity. cbn [scrub]. destruct (existsb _ _); reflexivity. Qed.

Lemma scrub_split e args :
  split_app_aux (scrub e) (map scrub args) =
  let '(h,xs) := split_app_aux e args in (scrub h,map scrub xs).
Proof.
  induction e in args |- *; try reflexivity.
  - cbn [split_app_aux scrub]. destruct (existsb _ _); reflexivity.
  - exact (IHe1 (e2 :: args)).
Qed.
End Erase.

Lemma scrub_check st e :
  valid_ind_app st (scrub (stats_params st) e) = valid_ind_app st e.
Proof.
  unfold valid_ind_app, split_app. pose proof (scrub_split (stats_params st) e []) as q. cbn [map] in q. rewrite q.
  destruct (split_app_aux e []) as [h xs].
  generalize 0 as i. induction (stats_types st) as [|t ts ih]; intro i; [reflexivity|].
  cbn [valid_ind_app_at]. rewrite scrub_head, length_map, firstn_map, skipn_map,
      scrub_list, scrub_exists, ih; [reflexivity|apply incl_refl].
Qed.

(** Removing raw binders with a fixed dummy has the same effect
    on the erased result as using the successive actual fresh IDs. *)
Fixpoint preview depth e :=
  match depth, e with
  | S k, EPi _ _ _ b => preview k (instantiate b dummy)
  | _, _ => e
  end.

Lemma raw_telescope params env n us depth fuel ps s e xs body post base pend :
  name_eqb n core_zero_name = false -> name_eqb n core_succ_name = false ->
  ind_head env n -> numbered base params pend -> ist_next pend <= ist_next s ->
  head e = EConst n us ->
  open_telescope depth fuel env ps s e = Accept (xs,body,post) ->
  scrub params body = preview depth (scrub params e).
Proof.
  intros z succ ind fresh.
  induction depth as [|k ih] in s,e,xs |- *; intros le h o; [discriminate|].
  cbn [open_telescope] in o.
  destruct (whnf fuel env ps (ist_context s) e) as [y| |] eqn:q; try discriminate.
  pose proof (whnf_raw z succ ind h q) as eq. subst y.
  destruct e; try discriminate; try solve [injection o as <- <- <-; reflexivity].
  cbn [bind] in o.
  destruct (checked_domain fuel env ps s e1) as [a| |] eqn:d; try discriminate.
  cbn [bind] in o.
  destruct (ind_fresh s n0 b a) as [x r] eqn:f.
  destruct (open_telescope k fuel env ps r (instantiate e2 (local_expr x)))
    as [[[ys v] u]| |] eqn:t; try discriminate.
  injection o as <- <- <-.
  assert (f1 : local_expr x = marker (ist_next s)).
  { change (local_expr x = local_expr (fst (ind_fresh s n0 b a))). now rewrite f. }
  assert (f2 : ist_next r = S (ist_next s)).
  { change (ist_next r = ist_next (snd (ind_fresh s n0 b a))). now rewrite f. }
  rewrite (ih _ _ _ ltac:(rewrite f2; lia) (@head_sub e2 n us 0 (local_expr x) h) t).
  cbn [scrub preview]. unfold instantiate. rewrite f1.
  unfold marker. rewrite scrub_sub; [reflexivity|exact (scrub_fresh fresh le)].
Qed.

Theorem reopen st fuel env env' ps s r raw ty ty' xs body a ys body' b i base pend n us :
  head raw = EConst n us ->
  name_eqb n core_zero_name = false -> name_eqb n core_succ_name = false ->
  ind_head env n -> ind_head env' n ->
  numbered base (stats_params st) pend ->
  ist_next pend <= ist_next s -> ist_next s <= ist_next r ->
  apply_parameters (stats_params st) fuel env ps s raw = Accept ty ->
  open_telescope fuel fuel env ps s ty = Accept (xs,body,a) ->
  valid_ind_app st body = Some i ->
  apply_parameters (stats_params st) fuel env' ps r raw = Accept ty' ->
  open_telescope fuel fuel env' ps r ty' = Accept (ys,body',b) ->
  valid_ind_app st body' = Some i.
Proof.
  intros h z succ look look' f le ge p q valid p' q'.
  destruct (raw_parameters z succ look h p) as [e hd].
  destruct (raw_parameters z succ look' h p') as [e' hd'].
  pose proof (raw_telescope z succ look f le hd q) as old.
  pose proof (raw_telescope z succ look' f (Nat.le_trans _ _ _ le ge) hd' q') as new.
  rewrite e in old. rewrite e' in new.
  rewrite <- scrub_check, new, <- old, scrub_check. exact valid.
Qed.

Print Assumptions spine_rebuild.
Print Assumptions spine_sub.
Print Assumptions head_sub.
Print Assumptions core_const.
Print Assumptions rigid_round.
Print Assumptions whnf_raw.
Print Assumptions raw_parameters.
Print Assumptions scrub_fresh.
Print Assumptions scrub_sub.
Print Assumptions scrub_has.
Print Assumptions scrub_arg.
Print Assumptions scrub_list.
Print Assumptions scrub_exists.
Print Assumptions scrub_head.
Print Assumptions scrub_split.
Print Assumptions scrub_check.
Print Assumptions raw_telescope.
Print Assumptions reopen.
