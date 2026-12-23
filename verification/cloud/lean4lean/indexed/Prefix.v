(** Admit any of the three singleton blocks over an arbitrary executable
    environment. The returned list prepends the generated declarations.
    No invariant about the old declarations is assumed. *)
From Stdlib Require Import List Bool Arith.
From LeanPort Require Import Syntax Checker Declarations InductiveUtils Inductive.
From Joint Require Import Generated Singleton.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition available env :=
  forallb (fun n => match find_decl n env with None => true | _ => false end)
    [owner; maker; rec_name owner].

Definition fresh_names env :=
  find_decl owner env = None /\ find_decl maker env = None /\
  find_decl (rec_name owner) env = None.

Lemma available_iff env : available env = true <-> fresh_names env.
Proof.
  unfold available, fresh_names. cbn [forallb].
  destruct (find_decl owner env), (find_decl maker env), (find_decl (rec_name owner) env);
    cbn; intuition discriminate.
Qed.

(** The family checks consult the old environment only for its own name.
    Constructor checking finds the family at the front. In particular,
    the indexed head dispatches as an inductive before natural-number
    reduction could depend on any primitive declarations in the tail. *)
Lemma checked_family n env s :
  find_decl owner env = None ->
  check_inductive_types [spec s] n env [] [] None initial_ind_state =
  if S (nindices s) <=? n then Accept ([checked s], state s) else Decline OutOfFuel.
Proof.
  intro o. cbn [check_inductive_types spec spec_decl family decl_name].
  unfold check_header. rewrite o. destruct n as [|[|n]], s; reflexivity.
Qed.

Lemma checked_ctor n env s :
  find_decl maker env = None ->
  check_all_ctors [checked s] n (family s :: env) [] (stats s) (state s) =
  if 2 <=? n then Accept ([constructor_at s], after s) else Decline OutOfFuel.
Proof.
  intro m. cbn [check_all_ctors check_ctors checked checked_spec spec spec_ctors
    constructor_at decl_name].
  unfold check_header.
  change (find_decl maker (family s :: env)) with (find_decl maker env).
  rewrite m. destruct n as [|[|n]], s; reflexivity.
Qed.

Theorem generated n env s :
  derive_inductive n env [] 0 [spec s] =
  if available env then build n s else Reject DuplicateDeclaration.
Proof.
  unfold derive_inductive.
  cbn [map flat_map app ind_names all_ctor_names spec spec_decl spec_ctors
    decl_name family constructor_at].
  fold (available env).
  destruct (available env) eqn:q; [|reflexivity].
  apply available_iff in q as [o [m _]].
  cbn [open_parameters bind].
  rewrite (checked_family n s o).
  destruct (S (nindices s) <=? n) eqn:enough.
  - cbn [bind map app].
    change (Build_ind_stats [] [checked s] [owner] [] (checked_level (checked s))
      (match decl_kind_of (family s) with DInductive i => ind_is_unsafe i | _ => false end)
      (state s)) with (stats s).
    rewrite (proj1 (proj2 (checked_headers 0 s))).
    rewrite (checked_ctor n s m).
    destruct n as [|[|n]], s; reflexivity.
  - rewrite Singleton.generated. destruct n as [|[|n]], s; try reflexivity; discriminate.
Qed.

Theorem recursors_forced n env s recs ds :
  admit_inductive n env [family s] [constructor_at s] recs = Accept ds ->
  fresh_names env /\ 2 <= n /\ ds = block s ++ env.
Proof.
  intro h. destruct (generated_only h) as [d [rest [i [sp [out [e [a [b [c [_ ->]]]]]]]]]].
  injection e as <- <-. cbn [decl_kind_of family] in a. injection a as <-.
  change (Accept [spec s] = Accept sp) in b. injection b as <-.
  change (derive_inductive n env [] 0 [spec s] = Accept out) in c.
  rewrite generated in c. destruct (available env) eqn:q; [|discriminate].
  split; [now apply available_iff|].
  rewrite Singleton.generated in c. destruct (2 <=? n) eqn:ok; [|discriminate].
  injection c as <-. split; [now apply Nat.leb_le|reflexivity].
Qed.

Definition unused env n := match find_decl n env with None => true | _ => false end.
Definition free_list env ds := forallb (unused env) (ind_names ds).

Lemma found_name n ds d : find_decl n ds = Some d -> In n (ind_names ds).
Proof.
  induction ds as [|x xs ih]; [discriminate|].
  cbn [ind_names map find_decl]. destruct (name_eqb n (decl_name x)) eqn:e.
  - intro. left. symmetry. now apply name_eqb_eq.
  - intro h. right. exact (ih h).
Qed.

(** Each proposed name must occur in the generated block. Thus freshness
    of that block also covers the earlier checks on arbitrary proposals. *)
Lemma verified_free env sources actual :
  verify_members sources actual = Accept tt ->
  free_list env actual = true -> free_list env sources = true.
Proof.
  revert actual. induction sources as [|d ds ih]; intros actual h f; [reflexivity|].
  cbn [verify_members] in h. destruct (find_decl (decl_name d) actual) eqn:p; [|discriminate].
  apply accepted_bind in h as [[] [_ h]].
  unfold free_list in f |- *. rewrite forallb_forall in f.
  cbn [ind_names map forallb]. apply andb_true_iff. split.
  - apply f. eapply found_name; exact p.
  - eapply ih; [exact h|].
    unfold free_list. rewrite forallb_forall. intros n e. apply f.
    apply in_map_iff in e as [x [<- e]]. apply filter_In in e as [e _]. now apply in_map.
Qed.

Lemma proposals_free n base env s recs ds :
  admit_inductive n base [family s] [constructor_at s] recs = Accept ds ->
  fresh_names env ->
  free_list env ([family s] ++ [constructor_at s] ++ recs) = true.
Proof.
  intros h fresh.
  destruct (recursors_forced h) as [_ [_ result]].
  destruct (generated_only h) as [d [rest [i [sp [out [_ [_ [_ [_ [ok ->]]]]]]]]]].
  apply app_inv_tail in result. subst out.
  eapply verified_free; [exact ok|].
  destruct fresh as [o [m f]]. unfold free_list, unused.
  cbn [ind_names map block recAt constructor_at family decl_name forallb].
  now rewrite f, m, o.
Qed.

Lemma prepare_same env types ctors recs :
  free_list env (types ++ ctors ++ recs) = true ->
  prepare_inductive env types ctors recs = prepare_inductive [] types ctors recs.
Proof.
  intro ok. destruct types as [|d ds]; [reflexivity|].
  unfold prepare_inductive. unfold free_list, unused in ok. rewrite ok.
  assert (forall ns, forallb (fun n : name =>
    match find_decl n [] with None => true | _ => false end) ns = true) as empty.
  { intro ns. apply forallb_forall. intros. reflexivity. }
  now rewrite empty.
Qed.

Lemma replay n env s recs ds :
  fresh_names env ->
  free_list env ([family s] ++ [constructor_at s] ++ recs) = true ->
  (admit_inductive n env [family s] [constructor_at s] recs = Accept (ds ++ env) <->
   admit_inductive n [] [family s] [constructor_at s] recs = Accept ds).
Proof.
  intros fresh free. unfold admit_inductive. rewrite (prepare_same free).
  destruct (prepare_inductive [] [family s] [constructor_at s] recs)
    as [p| |] eqn:prep; try solve [split; discriminate].
  destruct (prepare_success prep) as [d [rest [i [sp [e [a [b ->]]]]]]].
  injection e as <- <-. cbn [decl_kind_of family] in a. injection a as <-.
  change (Accept [spec s] = Accept sp) in b. injection b as <-.
  cbn [bind decl_params family ind_num_params existsb decl_kind_of ind_num_nested Nat.eqb negb orb].
  rewrite generated, (proj2 (available_iff _) fresh).
  change (derive_inductive n [] [] 0 [spec s]) with (build n s).
  destruct (build n s) as [out| |]; try solve [split; discriminate].
  cbn [bind].
  destruct (verify_members ([family s] ++ [constructor_at s] ++ recs) out)
    as [[]| |]; cbn [bind]; try solve [split; discriminate].
  rewrite app_nil_r. split.
  - injection 1 as eq. f_equal. now apply app_inv_tail in eq.
  - injection 1 as ->. reflexivity.
Qed.

(** Compare successful admissions only. A malformed proposal may be
    rejected earlier when it collides with an old declaration. *)
Theorem transport n env s recs ds :
  admit_inductive n env [family s] [constructor_at s] recs = Accept ds <->
  fresh_names env /\
  admit_inductive n [] [family s] [constructor_at s] recs = Accept (block s) /\
  ds = block s ++ env.
Proof.
  split.
  - intro h. destruct (recursors_forced h) as [fresh [_ ->]].
    split; [exact fresh|]. split; [|reflexivity].
    apply (proj1 (@replay n env s recs (block s) fresh (proposals_free h fresh))). exact h.
  - intros [fresh [h ->]].
    apply (proj2 (@replay n env s recs (block s) fresh (proposals_free h fresh))). exact h.
Qed.

Theorem accepted_iff n env s large ds :
  admit_inductive n env [family s] [constructor_at s] [recAt s large] = Accept ds <->
  fresh_names env /\ 2 <= n /\ large = displayed s /\ ds = block s ++ env.
Proof. rewrite transport. fold (attempt n s large). rewrite Singleton.accepted_iff. tauto. Qed.

(** For the two explicit proposals we can also compare failures.
    A duplicate name is checked before any fuel is consumed. *)
Theorem verdict n env s large :
  admit_inductive n env [family s] [constructor_at s] [recAt s large] =
    if available env then
      if 2 <=? n then
        if Bool.eqb large (displayed s) then Accept (block s ++ env)
        else Reject MalformedDeclaration
      else Decline OutOfFuel
    else Reject DuplicateDeclaration.
Proof.
  assert (prepare_inductive env [family s] [constructor_at s] [recAt s large] =
    if available env then Accept ([],0,[spec s]) else Reject DuplicateDeclaration) as prep.
  { unfold prepare_inductive.
    cbn [app ind_names map decl_name family constructor_at recAt decl_kind_of].
    fold (available env). destruct (available env); reflexivity. }
  unfold admit_inductive. rewrite prep. destruct (available env) eqn:q; [|reflexivity].
  cbn [bind existsb decl_kind_of family ind_num_nested Nat.eqb negb orb].
  rewrite generated, q, Singleton.generated.
  destruct (2 <=? n), s, large; reflexivity.
Qed.

Print Assumptions available_iff.
Print Assumptions checked_family.
Print Assumptions checked_ctor.
Print Assumptions generated.
Print Assumptions recursors_forced.
Print Assumptions found_name.
Print Assumptions verified_free.
Print Assumptions proposals_free.
Print Assumptions prepare_same.
Print Assumptions replay.
Print Assumptions transport.
Print Assumptions accepted_iff.
Print Assumptions verdict.
