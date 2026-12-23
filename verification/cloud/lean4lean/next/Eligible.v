(** A semantic reading of the singleton test in LeanPort.Inductive.
    The level comparison is extensional once it returns. The occurrence
    test on the opened constructor result is literal membership. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax Universes UniverseSoundness Checker InductiveUtils Inductive.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

(** At the all-ones assignment even a guarded variable is positive.
    With k=0, a successful normalization at level zero always has
    the empty list of atoms. This includes nested maxima and imax. *)
Lemma no_atoms fuel u path ss :
  normalize_aux fuel u path 0 = Accept ss ->
  level_eval (fun _ => 1) u = 0 -> ss = [].
Proof.
  revert u ss path. induction fuel as [|fuel ih]; intros u ss path h z; [discriminate|].
  destruct u as [|u|u v|u v|n|n]; cbn [level_eval] in z; try discriminate.
  - inversion h. reflexivity.
  - simpl in h. unfold combine_levels in h. split_normalization h.
    injection h as <-. rewrite (ih _ _ _ Hnorm ltac:(lia)), (ih _ _ _ Hnorm0 ltac:(lia)).
    reflexivity.
  - assert (vz : level_eval (fun _ => 1) v = 0).
    { destruct (level_eval (fun _ => 1) v); lia. }
    destruct v as [|v|v w|v w|n|n]; cbn [level_eval] in vz; try discriminate.
    + inversion h. reflexivity.
    + simpl in h. unfold combine_levels in h. split_normalization h.
      injection h as <-.
      rewrite (ih _ _ _ Hnorm), (ih _ _ _ Hnorm0); [reflexivity| |];
        cbn [level_eval].
      * replace (level_eval (fun _ => 1) w) with 0 by lia. reflexivity.
      * replace (level_eval (fun _ => 1) v) with 0 by lia. reflexivity.
    + simpl in h. unfold combine_levels in h. split_normalization h.
      injection h as <-.
      rewrite (ih _ _ _ Hnorm), (ih _ _ _ Hnorm0); [reflexivity| |];
        cbn [level_eval]; destruct (level_eval (fun _ => 1) w); lia.
Qed.

(** No extra fuel hypothesis is required beyond the returned Boolean. *)
Theorem field_zero_exact fuel u p : level_equiv fuel u LZero = Accept p ->
  (p = true <-> forall rho, level_eval rho u = 0).
Proof.
  intro h. split.
  - intros -> rho. exact (level_equiv_sound fuel rho u LZero h).
  - intro eq. unfold level_equiv, normalize_level in h.
    destruct (level_has_meta u); [discriminate|].
    destruct (normalize_aux fuel u [] 0) as [ss| |] eqn:a; try discriminate.
    rewrite (no_atoms a (eq _)) in h. destruct fuel; [discriminate|]. now inversion h.
Qed.

Lemma literal_index x args :
  existsb (expr_eqb (local_expr x)) args = true <-> In (local_expr x) args.
Proof.
  rewrite existsb_exists. unfold local_expr. split.
  - intros [e [m eq]]. destruct e; try discriminate.
    cbn in eq. apply name_eqb_eq in eq. now rewrite eq.
  - intro m. exists (EFVar (il_id x)). split; [exact m|apply name_eqb_refl].
Qed.

Section Field.
Context (fuel:nat) (env:environment) (ps:list name) (st:ind_state) (args:list expr).

Definition check_one (x:ind_local) :=
  u <- ind_sort fuel env ps st (il_type x) ;;
  p <- level_equiv fuel u LZero ;;
  Accept (p || existsb (expr_eqb (local_expr x)) args).

Definition resolved (x:ind_local) :=
  exists u p, ind_sort fuel env ps st (il_type x) = Accept u /\
    level_equiv fuel u LZero = Accept p.

Definition eligible (x:ind_local) :=
  forall u, ind_sort fuel env ps st (il_type x) = Accept u ->
    (forall rho, level_eval rho u = 0) \/ In (local_expr x) args.

Lemma one_exact x b :
  check_one x = Accept b <-> resolved x /\ (b = true <-> eligible x).
Proof.
  unfold check_one, resolved, eligible. split.
  - destruct (ind_sort fuel env ps st (il_type x)) as [u| |] eqn:eval; try discriminate.
    cbn [bind].
    destruct (level_equiv fuel u LZero) as [p| |] eqn:e; try discriminate.
    injection 1 as <-. split; [now exists u,p|].
    rewrite orb_true_iff, (field_zero_exact e).
    split.
    + intros [h|h] v eq; injection eq as <-; [now left|right; exact (proj1 (literal_index x args) h)].
    + intro h. destruct (h _ eq_refl) as [a|a]; [now left|right; exact (proj2 (literal_index x args) a)].
  - intros [[u [p [e q]]] h]. rewrite e. cbn [bind]. rewrite q.
    rewrite e in h. cbn [bind].
    assert (equiv : b = true <-> p || existsb (expr_eqb (local_expr x)) args = true).
    { rewrite h, orb_true_iff, (field_zero_exact q), literal_index.
      split; [intro f; exact (f _ eq_refl)|intros f v eq; injection eq as <-; exact f]. }
    destruct b, (p || existsb (expr_eqb (local_expr x)) args); intuition congruence.
Qed.

Lemma all_exact xs b :
  (checks <- map_result check_one xs ;; Accept (forallb (fun v => v) checks)) = Accept b <->
  Forall resolved xs /\ (b = true <-> Forall eligible xs).
Proof.
  induction xs as [|x xs ih] in b |- *.
  - cbn. rewrite !Forall_nil_iff. intuition congruence.
  - rewrite !Forall_cons_iff. cbn [map_result]. split.
    + destruct (check_one x) as [p| |] eqn:one; try discriminate.
      destruct (map_result check_one xs) as [checks| |] eqn:tail; try discriminate.
      injection 1 as <-. destruct (proj1 (one_exact _ _) one) as [ok a].
      destruct (proj1 (ih (forallb (fun v => v) checks)) eq_refl) as [oks c].
      cbn [forallb]. rewrite andb_true_iff. tauto.
    + intros [[r rs] h]. destruct r as [u [p [e q]]].
      assert (one : check_one x = Accept (p || existsb (expr_eqb (local_expr x)) args)).
      { unfold check_one. rewrite e. cbn [bind]. now rewrite q. }
      rewrite one. destruct (proj1 (one_exact _ _) one) as [_ a].
      assert (exists checks, map_result check_one xs = Accept checks) as [checks tail].
      { clear ih h. induction rs as [|y ys [v [j [f l]]] _ [cs tail]].
        - exists []. reflexivity.
        - cbn [map_result]. rewrite tail. unfold check_one at 1. rewrite f. cbn [bind]. rewrite l. eexists. reflexivity. }
      rewrite tail. rewrite tail in ih.
      destruct (proj1 (ih (forallb (fun v => v) checks)) eq_refl) as [_ c].
      cbn [bind forallb]. rewrite <- a, <- c, <- andb_true_iff in h.
      destruct b, ((p || existsb (expr_eqb (local_expr x)) args) && forallb (fun v => v) checks);
        intuition congruence.
Qed.
End Field.

(** An exact statement about the actual gate, for any singleton
    constructor and number of parameters, fields and indices. Include
    successful telescope opening and fuel obligations on the right:
    an error or timeout does not count as small elimination. *)
Theorem singleton_exact fuel env ps st s t c b :
  level_never_zero (stats_result st) = false ->
  stats_types st = [t] -> spec_ctors (checked_spec t) = [c] ->
  (large_elimination fuel env ps st s = Accept b <->
   exists ty xs body post,
     apply_parameters (stats_params st) fuel env ps s (decl_type c) = Accept ty /\
     open_telescope fuel fuel env ps s ty = Accept (xs,body,post) /\
     Forall (resolved fuel env ps post) xs /\
     (b = true <-> Forall (eligible fuel env ps post (snd (split_app body))) xs)).
Proof.
  intros low one just. unfold large_elimination. rewrite low, one, just.
  split.
  - destruct (apply_parameters (stats_params st) fuel env ps s (decl_type c)) as [ty| |] eqn:a;
      try discriminate. cbn [bind].
    destruct (open_telescope fuel fuel env ps s ty) as [[[xs body] post]| |] eqn:o;
      try discriminate.
    intro checks. exists ty,xs,body,post. split; [reflexivity|].
    split; [exact o|]. exact (proj1 (@all_exact fuel env ps post (snd (split_app body)) xs b) checks).
  - intros [ty [xs [body [post [a [o checks]]]]]].
    rewrite a. cbn [bind]. rewrite o. exact (proj2 (@all_exact fuel env ps post (snd (split_app body)) xs b) checks).
Qed.

(** In particular, any field that can live above Prop must occur on
    its own in the result argument list if large elimination succeeds.
    At a declaration checked by check_ctors that list also starts
    with the parameters. *)
Theorem positive_occurs fuel env ps st s t c :
  level_never_zero (stats_result st) = false ->
  stats_types st = [t] -> spec_ctors (checked_spec t) = [c] ->
  large_elimination fuel env ps st s = Accept true ->
  exists ty xs body post,
    apply_parameters (stats_params st) fuel env ps s (decl_type c) = Accept ty /\
    open_telescope fuel fuel env ps s ty = Accept (xs,body,post) /\
    forall x u rho, In x xs -> ind_sort fuel env ps post (il_type x) = Accept u ->
       0 < level_eval rho u -> In (local_expr x) (snd (split_app body)).
Proof.
  intros low one just gate.
  destruct (proj1 (@singleton_exact fuel env ps st s t c true low one just) gate)
    as [ty [xs [body [post [a [o [_ ok]]]]]]].
  exists ty,xs,body,post. split; [exact a|]. split; [exact o|].
  intros x u rho member sort pos.
  destruct (proj1 (Forall_forall _ _) (proj1 ok eq_refl) x member u sort) as [zero|occurs].
  - rewrite (zero rho) in pos. lia.
  - exact occurs.
Qed.

Print Assumptions no_atoms.
Print Assumptions field_zero_exact.
Print Assumptions literal_index.
Print Assumptions one_exact.
Print Assumptions all_exact.
Print Assumptions singleton_exact.
Print Assumptions positive_occurs.
