(** Singleton blocks with a literal application of the owner at the
    result head, after stripping the raw Pi binders. The executable
    reserved-name test and the two lookups are recovered from success.
    No assumptions about the fields or index arguments are needed. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations InductiveUtils Inductive.
From Joint Require Import Generated Gate Eligible IndexGate GateTrace Reopen.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition direct_head d c := exists us, head (decl_type c) = EConst (decl_name d) us.

Lemma not_primitive ps np d c :
  check_primitive_inductive ps np [Build_ind_spec d [c]] = false.
Proof.
  destruct ps, np; try reflexivity.
  cbn [check_primitive_inductive spec_decl spec_ctors].
  destruct (expr_eqb _ _); reflexivity.
Qed.

Lemma not_reserved fuel env ps np d c out :
  derive_inductive fuel env ps np [Build_ind_spec d [c]] = Accept out ->
  name_mem (decl_name d) reserved_names = false.
Proof.
  unfold derive_inductive. intro h.
  do 3 (apply accepted_bind in h as [[] [_ h]]).
  apply accepted_bind in h as [[] [check _]]. apply required in check.
  rewrite not_primitive, andb_false_r, orb_false_l, negb_true_iff in check.
  cbn [ind_names map spec_decl List.app existsb] in check.
  exact (proj1 (proj1 (orb_false_iff _ _) check)).
Qed.

Lemma ordinary_owner fuel env ps np d c out :
  derive_inductive fuel env ps np [Build_ind_spec d [c]] = Accept out ->
  name_eqb (decl_name d) core_zero_name = false /\ name_eqb (decl_name d) core_succ_name = false.
Proof.
  intro ok. pose proof (not_reserved ok) as fresh.
  split; destruct (name_eqb _ _) eqn:e; try reflexivity;
    apply name_eqb_eq in e; rewrite e in fresh; discriminate.
Qed.

Section Singleton.
Context {fuel env ps np d c out st ctx s b t}
  (tr : trace fuel env ps np [Build_ind_spec d [c]] out st ctx s b)
  (one : stats_types st = [t]) (same : checked_spec t = Build_ind_spec d [c])
  (raw : direct_head d c).

Lemma revalidated ty xs body post :
  apply_parameters (stats_params st) fuel ctx ps s (decl_type c) = Accept ty ->
  open_telescope fuel fuel ctx ps s ty = Accept (xs,body,post) ->
  exists i, valid_ind_app st body = Some i.
Proof.
  intros a o. destruct raw as [us shape].
  assert (just : spec_ctors (checked_spec t) = [c]) by now rewrite same.
  destruct (checked_before tr one just) as
    [dc [ty0 [xs0 [body0 [i [_ [_ [a0 [o0 v0]]]]]]]]].
  destruct (trace_states tr) as [pend [p [le ge]]].
  destruct (owner_lookups tr one just) as [pre [after [data kind]]].
  unfold owner in pre, after. rewrite same in pre, after.
  destruct (ordinary_owner (tr_derive tr)) as [z succ].
  exists i. eapply (@reopen st fuel (header_env st env) ctx ps (stats_state st) s
    (decl_type c) ty0 ty xs0 body0 s xs body post i initial_ind_state pend (decl_name d) us).
  - exact shape.
  - exact z.
  - exact succ.
  - exists (derived_inductive st t), data. exact (conj pre kind).
  - exists (derived_inductive st t), data. exact (conj after kind).
  - exact p.
  - exact le.
  - exact ge.
  - exact a0.
  - exact o0.
  - exact v0.
  - exact a.
  - exact o.
Qed.

(** For a level that can be zero, the second opening both succeeds
    and passes the same result test as the first. *)
Theorem indexed_gate : level_never_zero (stats_result st) = false ->
  exists ty xs body post i,
    apply_parameters (stats_params st) fuel ctx ps s (decl_type c) = Accept ty /\
    open_telescope fuel fuel ctx ps s ty = Accept (xs,body,post) /\
    valid_ind_app st body = Some i /\
    Forall (resolved fuel ctx ps post) xs /\
    criterion fuel ctx ps st t b xs body post.
Proof.
  intro low.
  assert (just : spec_ctors (checked_spec t) = [c]) by now rewrite same.
  destruct (singleton_indices tr one just low)
    as [ty [xs [body [post [a [o [done test]]]]]]].
  destruct (revalidated a o) as [i v].
  exists ty,xs,body,post,i. exact (conj a (conj o (conj v (conj done (test i v))))).
Qed.
End Singleton.

Definition report fuel env ps np d c out :=
  exists st ctx s b t,
    trace fuel env ps np [Build_ind_spec d [c]] out st ctx s b /\
    stats_types st = [t] /\ checked_spec t = Build_ind_spec d [c] /\
    (((forall rho, 0 < level_eval rho (checked_level t)) /\ b = true) \/
     (level_never_zero (checked_level t) = false /\
      exists ty xs body post i,
        apply_parameters (stats_params st) fuel ctx ps s (decl_type c) = Accept ty /\
        open_telescope fuel fuel ctx ps s ty = Accept (xs,body,post) /\
        valid_ind_app st body = Some i /\
        Forall (resolved fuel ctx ps post) xs /\
        criterion fuel ctx ps st t b xs body post)).

Theorem generated_indices fuel env ps np d c out :
  direct_head d c ->
  derive_inductive fuel env ps np [Build_ind_spec d [c]] = Accept out ->
  report fuel env ps np d c out.
Proof.
  intros raw ok. destruct (derive_gate ok) as [st [ctx [s [b tr]]]].
  destruct (trace_one tr) as [t [one same]].
  exists st,ctx,s,b,t. split; [exact tr|]. split; [exact one|]. split; [exact same|].
  destruct (level_never_zero (stats_result st)) eqn:low.
  - left. split.
    + apply never_zero_exact. rewrite <- (tr_result tr one). exact low.
    + pose proof (tr_gate tr) as g. unfold large_elimination in g. rewrite low in g. congruence.
  - right. split; [now rewrite <- (tr_result tr one)|].
    exact (indexed_gate tr one same raw low).
Qed.

(** Admission with any supplied list of recursors. The only syntactic
    restriction beyond the singleton declaration counts is direct_head. *)
Theorem admitted_indices fuel env d c recs next :
  direct_head d c ->
  admit_inductive fuel env [d] [c] recs = Accept next ->
  exists i out, decl_kind_of d = DInductive i /\ next = out ++ env /\
    report fuel env (decl_params d) (ind_num_params i) d c out.
Proof.
  intros raw ok. destruct (admit_one ok) as [i [out [kind [gen [_ out_eq]]]]].
  exists i,out. exact (conj kind (conj out_eq (generated_indices raw gen))).
Qed.

(** Specialize to the four parameterized examples of IndexGate,
    including arbitrary lists of proposed recursors. The checked type
    has one index and the always-positive escape is impossible. *)
Section Fixture.
Import IndexGate.Example.

Lemma fixture_head extra direct : direct_head family (constructor_at extra direct).
Proof. destruct extra,direct; exists []; reflexivity. Qed.

Lemma fixture_header k extra direct out st ctx s b t :
  trace (3 + k) [] [] 1 [spec extra direct] out st ctx s b ->
  stats_types st = [t] -> t = checked extra direct.
Proof.
  intros tr one. destruct (tr_params tr) as [d [ds [body0 [pend [e [op [h _]]]]]]].
  injection e as <- <-.
  destruct (verified_stages k extra direct) as [p [types _]].
  change (open_parameters 1 (3+k) [] [] start (decl_type family) =
      Accept (stats_params st,body0,pend)) in op.
  rewrite p in op. injection op as params _ finish.
  change (snd p_pair = pend) in finish.
  rewrite <- params, <- finish, types, one in h. congruence.
Qed.

Theorem fixture_limit k extra direct recs next :
  admit_inductive (3 + k) [] [family] [constructor_at extra direct] recs = Accept next ->
  exists st ctx s b ty xs body post i,
    trace (3 + k) [] [] 1 [spec extra direct] next st ctx s b /\
    apply_parameters (stats_params st) (3+k) ctx [] s
      (decl_type (constructor_at extra direct)) = Accept ty /\
    open_telescope (3+k) (3+k) ctx [] s ty = Accept (xs,body,post) /\
    valid_ind_app st body = Some i /\
    let data := filter (data_field (3+k) ctx [] post) xs in
    (b = true <-> incl (local_exprs data) (ind_app_indices st body)) /\
    (b = true -> length data <= 1).
Proof.
  intro ok.
  destruct (admitted_indices (fixture_head extra direct) ok)
    as [info [out [kind [next_eq [st [ctx [s [b [t [tr [one [_ answer]]]]]]]]]]]].
  injection kind as <-. rewrite app_nil_r in next_eq. subst next.
  pose proof (@fixture_header k extra direct out st ctx s b t tr one) as checked_t.
  subst t. destruct answer as [[all _]|[_ [ty [xs [body [post [i [a [o [v [_ test]]]]]]]]]]].
  - specialize (all (fun _ => 0)). inversion all.
  - exists st,ctx,s,b,ty,xs,body,post,i. exact (conj tr (conj a (conj o (conj v test)))).
Qed.
End Fixture.

Print Assumptions not_primitive.
Print Assumptions not_reserved.
Print Assumptions ordinary_owner.
Print Assumptions revalidated.
Print Assumptions indexed_gate.
Print Assumptions generated_indices.
Print Assumptions admitted_indices.
Print Assumptions fixture_head.
Print Assumptions fixture_header.
Print Assumptions fixture_limit.
