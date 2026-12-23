(** A quantitative consequence of the large-elimination test. The
    parameter prefix must still be valid at the gate's own opening of
    the telescope. This is an explicit hypothesis, since the earlier
    constructor check uses a different state and environment. *)
From Stdlib Require Import String List Arith Lia Bool NArith.
From LeanPort Require Import Syntax Universes UniverseSoundness Checker Declarations InductiveUtils Inductive.
From Joint Require Import Eligible.
Import ListNotations.
Open Scope list_scope.
Set Implicit Arguments.
Unset Strict Implicit.

Definition marker i := EFVar (NameNum (NameStr NameAnon "_rocq_ind"%string) (N.of_nat i)).
Lemma marker_inj i j : marker i = marker j -> i = j.
Proof. unfold marker. intro h. injection h as h. now apply Nat2N.inj. Qed.

(** Newly opened binders occupy a consecutive range of fresh IDs. *)
Definition numbered (s : ind_state) (xs : list ind_local) (post : ind_state) :=
  local_exprs xs = map marker (seq (ist_next s) (length xs)) /\
  ist_next post = ist_next s + length xs.

Lemma numbered_nil s : numbered s [] s.
Proof. split; [reflexivity|cbn; lia]. Qed.

Lemma numbered_cons s n bi a xs post :
  numbered (snd (ind_fresh s n bi a)) xs post ->
  numbered s (fst (ind_fresh s n bi a) :: xs) post.
Proof.
  intros [h e]. split.
  - cbn [local_exprs map length seq]. change
      (marker (ist_next s) :: local_exprs xs =
       marker (ist_next s) :: map marker (seq (S (ist_next s)) (length xs))).
    f_equal. exact h.
  - cbn in e |- *. lia.
Qed.

Lemma telescope_numbered depth fuel env ps s ty xs body post :
  open_telescope depth fuel env ps s ty = Accept (xs,body,post) ->
  numbered s xs post.
Proof.
  revert s ty xs body post. induction depth as [|depth ih];
    intros s ty xs body post h; [discriminate|].
  cbn [open_telescope] in h.
  destruct (whnf fuel env ps (ist_context s) ty) as [t| |] eqn:w; try discriminate.
  destruct t; try solve [injection h as <- <- <-; apply numbered_nil].
  cbn [bind] in h.
  match type of h with context [checked_domain _ _ _ _ ?a] =>
    destruct (checked_domain fuel env ps s a) as [a'| |] eqn:d; try discriminate end.
  cbn [bind] in h.
  destruct (ind_fresh s n b a') as [x r] eqn:f.
  match type of h with context [open_telescope _ _ _ _ ?r ?b] =>
    destruct (open_telescope depth fuel env ps r b) as [[[ys v] u]| |] eqn:o; try discriminate end.
  injection h as <- <- <-. pose proof (@numbered_cons s n b a' ys u) as step.
  rewrite f in step. apply step. eapply ih; exact o.
Qed.

Lemma params_numbered count fuel env ps s ty xs body post :
  open_parameters count fuel env ps s ty = Accept (xs,body,post) ->
  numbered s xs post.
Proof.
  revert s ty xs body post. induction count as [|count ih];
    intros s ty xs body post h; [injection h as <- <- <-; apply numbered_nil|].
  cbn [open_parameters] in h.
  destruct (whnf fuel env ps (ist_context s) ty) as [t| |] eqn:w; try discriminate.
  destruct t; try discriminate. cbn [bind] in h.
  match type of h with context [checked_domain _ _ _ _ ?a] =>
    destruct (checked_domain fuel env ps s a) as [a'| |] eqn:d; try discriminate end.
  cbn [bind] in h.
  destruct (ind_fresh s n b a') as [x r] eqn:f.
  match type of h with context [open_parameters _ _ _ _ ?r ?b] =>
    destruct (open_parameters count fuel env ps r b) as [[[ys v] u]| |] eqn:o; try discriminate end.
  injection h as <- <- <-. pose proof (@numbered_cons s n b a' ys u) as step.
  rewrite f in step. apply step. eapply ih; exact o.
Qed.

Lemma numbered_disjoint a params b c xs d :
  numbered a params b -> ist_next b <= ist_next c -> numbered c xs d ->
  forall e, In e (local_exprs xs) -> ~ In e (local_exprs params).
Proof.
  intros [p en] le [f _] e. rewrite p, f. intros i j.
  apply in_map_iff in i. apply in_map_iff in j.
  destruct i as [r [<- i]]. destruct j as [t [eq j]].
  apply marker_inj in eq. apply in_seq in i. apply in_seq in j. lia.
Qed.

Lemma distinct_filter (xs : list ind_local) f :
  NoDup (local_exprs xs) -> NoDup (local_exprs (filter f xs)).
Proof.
  induction xs as [|x xs ih]; [intros; constructor|].
  cbn. intro h. inversion h as [|a l out rest]; subst.
  destruct (f x); [constructor|now apply ih].
  - intro m. apply out. apply in_map_iff in m. destruct m as [y [<- m]].
    apply in_map. now apply filter_In in m as [m _].
  - now apply ih.
Qed.

Lemma numbered_distinct s xs post : numbered s xs post -> NoDup (local_exprs xs).
Proof.
  intros [h _]. rewrite h. generalize (seq_NoDup (length xs) (ist_next s)).
  generalize (seq (ist_next s) (length xs)).
  intros l L. induction L as [|x ys notin n ih]; [constructor|].
  constructor; [|exact ih]. intro e. apply in_map_iff in e as [y [k m]].
  apply marker_inj in k. subst y. contradiction.
Qed.

Lemma list_locals args xs :
  list_eqb expr_eqb args (local_exprs xs) = true -> args = local_exprs xs.
Proof.
  revert xs. induction args as [|a args ih]; intros [|x xs]; try discriminate; [reflexivity|].
  cbn [local_exprs map list_eqb]. rewrite andb_true_iff. intros [e tail].
  destruct a; try discriminate. cbn in e. apply name_eqb_eq in e. subst. f_equal.
  exact (ih _ tail).
Qed.

(** Successful validation supplies both the parameter prefix and the
    exact number of index positions. *)
Lemma valid_spine st t body j :
  stats_types st = [t] -> valid_ind_app st body = Some j ->
  snd (split_app body) = local_exprs (stats_params st) ++ ind_app_indices st body /\
  length (ind_app_indices st body) = length (checked_indices t).
Proof.
  intros one app. unfold valid_ind_app in app. unfold ind_app_indices.
  destruct (split_app body) as [hd args]. rewrite one in app.
  cbn [valid_ind_app_at] in app.
  match type of app with context [if ?b then _ else _] =>
    destruct b eqn:q; [|discriminate] end.
  repeat rewrite andb_true_iff in q. destruct q as [[[_ len] pre] _].
  apply Nat.eqb_eq in len. apply list_locals in pre. cbn [snd]. split.
  - rewrite <- pre. now rewrite firstn_skipn.
  - rewrite length_skipn. lia.
Qed.

Section Fields.
Context (fuel:nat) (env:environment) (ps:list name) (post:ind_state).

(** This Boolean is used only once the level checks have returned. *)
Definition data_field x :=
  match ind_sort fuel env ps post (il_type x) with
  | Accept u =>
    match level_equiv fuel u LZero with
    | Accept false => true
    | _ => false
    end
  | _ => false
  end.

Lemma data_exact x : resolved fuel env ps post x ->
  (data_field x = true <->
   exists u, ind_sort fuel env ps post (il_type x) = Accept u /\
     ~ (forall rho, level_eval rho u = 0)).
Proof.
  intros [u [p [a q]]]. unfold data_field. rewrite a, q.
  split.
  - intro h. exists u. split; [reflexivity|].
    rewrite <- (field_zero_exact q). destruct p; congruence.
  - intros [v [e h]]. injection e as <-. rewrite <- (field_zero_exact q) in h.
    destruct p; congruence.
Qed.

Lemma all_data args xs : Forall (resolved fuel env ps post) xs ->
  (Forall (eligible fuel env ps post args) xs <->
   incl (local_exprs (filter data_field xs)) args).
Proof.
  intro resolved_all. rewrite Forall_forall in resolved_all |- *. split.
  - intros H e m. apply in_map_iff in m as [x [<- a]].
    apply filter_In in a as [i d]. apply (data_exact (resolved_all _ i)) in d.
    destruct d as [u [q h]]. destruct (H _ i u q); [contradiction|assumption].
  - intros incl x i u q.
    destruct (resolved_all _ i) as [v [p [e h]]]. rewrite q in e. injection e as <-.
    destruct p.
    + left. exact (proj1 (field_zero_exact h) eq_refl).
    + right. apply incl, in_map. apply filter_In. split; [exact i|].
      unfold data_field. now rewrite q, h.
Qed.
End Fields.

(** With these side conditions, the actual Boolean tests inclusion
    in just the indices. Each distinct data field consumes at least one
    index position, including in the presence of arbitrary proof fields. *)
Theorem gate_indices fuel env ps st s t c b ty xs body post j base param_end :
  level_never_zero (stats_result st) = false ->
  stats_types st = [t] -> spec_ctors (checked_spec t) = [c] ->
  apply_parameters (stats_params st) fuel env ps s (decl_type c) = Accept ty ->
  open_telescope fuel fuel env ps s ty = Accept (xs,body,post) ->
  numbered base (stats_params st) param_end -> ist_next param_end <= ist_next s ->
  valid_ind_app st body = Some j ->
  large_elimination fuel env ps st s = Accept b ->
  let data := filter (data_field fuel env ps post) xs in
  (b = true <-> incl (local_exprs data) (ind_app_indices st body)) /\
  (b = true -> length data <= length (checked_indices t)).
Proof.
  intros low one just a o params le valid gate data.
  destruct (proj1 (@singleton_exact fuel env ps st s t c b low one just) gate)
    as [ty' [ys [w [u [a' [o' [done ok]]]]]]].
  rewrite a in a'. injection a' as <-. rewrite o in o'. injection o' as <- <- <-.
  pose proof (telescope_numbered o) as fields.
  destruct (valid_spine one valid) as [pre len].
  rewrite (all_data _ done), pre in ok. fold data in ok.
  assert (criterion : b = true <-> incl (local_exprs data) (ind_app_indices st body)).
  { rewrite ok. split.
    - intros both e m. destruct (in_app_or _ _ _ (both _ m)) as [left|right]; [|exact right].
      exfalso. apply (numbered_disjoint params le fields (e := e)); [|exact left].
      apply in_map_iff in m as [x [<- h]]. apply in_map. now apply filter_In in h as [h _].
    - intros right e m. apply in_or_app. right. exact (right _ m). }
  split; [exact criterion|]. intro yes. apply criterion in yes.
  rewrite <- len, <- (length_map local_expr data).
  apply NoDup_incl_length; [|exact yes]. apply distinct_filter. exact (numbered_distinct fields).
Qed.

(** A genuinely parameterized block. The second field can be a proof
    of P or another proposition. The result index can be the first
    field Q or a second occurrence of the parameter P. *)
Module Example.
Definition owner := NameNum NameAnon 52%N.
Definition maker := NameNum NameAnon 53%N.
Definition param := NameStr NameAnon "P"%string.
Definition idx := NameStr NameAnon "i"%string.
Definition first := NameStr NameAnon "Q"%string.
Definition second := NameStr NameAnon "h"%string.
Definition prop := ESort LZero.
Definition family :=
  {| decl_name := owner; decl_params := []; decl_value := None;
     decl_type := EPi param BDefault prop (EPi idx BDefault prop prop);
     decl_hints := HintOpaque;
     decl_kind_of := DInductive
       {| ind_num_params := 1; ind_num_indices := 1; ind_all := [owner];
          ind_ctors := [maker]; ind_num_nested := 0; ind_is_rec := false;
          ind_is_reflexive := false; ind_is_unsafe := false |} |}.
Definition into (direct:bool) p q :=
  EApp (EApp (EConst owner []) p) (if direct then q else p).
Definition other (extra:bool) p := if extra then prop else p.
Definition fields extra direct p1 p2 :=
  EPi first BDefault prop
    (EPi second BDefault (other extra p1) (into direct p2 (EBVar 1))).
Definition constructor_at extra direct :=
  {| decl_name := maker; decl_params := []; decl_value := None;
     decl_type := EPi param BDefault prop (fields extra direct (EBVar 1) (EBVar 2));
     decl_hints := HintOpaque;
     decl_kind_of := DConstructor
       {| ctor_induct := owner; ctor_index := 0; ctor_num_params := 1;
          ctor_num_fields := 2; ctor_is_unsafe := false |} |}.
Definition spec extra direct := Build_ind_spec family [constructor_at extra direct].
Definition answer extra direct := negb extra && direct.
Definition rec_levels extra direct :=
  if answer extra direct then [NameNum (NameStr NameAnon "_rocq_elim"%string) 0%N] else [].

Theorem short_fuel k extra direct : k < 3 ->
  derive_inductive k [] [] 1 [spec extra direct] = Decline OutOfFuel.
Proof. intro h. destruct k as [|[|[|k]]]; [| | |lia]; destruct extra,direct; reflexivity. Qed.

(** Materialize four candidate recursors once to keep conversion small.
    [roundtrip] checks these concrete witnesses by reflexivity at every
    fuel from three on. *)
Definition candidate extra direct :=
  match derive_inductive 3 [] [] 1 [spec extra direct] with
  | Accept (r :: _) => r
  | _ => family
  end.

Definition recFT := Eval vm_compute in candidate false true.
Definition recFF := Eval vm_compute in candidate false false.
Definition recTT := Eval vm_compute in candidate true true.
Definition recTF := Eval vm_compute in candidate true false.

Theorem roundtrip k extra direct :
  exists r, let out := [r;constructor_at extra direct;family] in
  derive_inductive (3 + k) [] [] 1 [spec extra direct] = Accept out /\
  decl_params r = rec_levels extra direct /\
  admit_inductive (3 + k) [] [family] [constructor_at extra direct] [r] = Accept out.
Proof. destruct extra, direct; [exists recTT|exists recTF|exists recFT|exists recFF]; repeat split; reflexivity. Qed.

(** Track the actual states before and after the constructor is added. *)
Definition start := initial_ind_state.
Definition p_pair := ind_fresh start param BDefault prop.
Definition p := fst p_pair.
Definition pv := local_expr p.
Definition i_pair := ind_fresh (snd p_pair) idx BDefault prop.
Definition header_state := snd i_pair.
Definition checked extra direct := Build_ind_checked (spec extra direct) [fst i_pair] LZero.
Definition stats extra direct :=
  Build_ind_stats [p] [checked extra direct] [owner] [] LZero false header_state.
Definition q_pair s := ind_fresh s first BDefault prop.
Definition h_pair extra s := ind_fresh (snd (q_pair s)) second BDefault (other extra pv).
Definition gate_state extra := snd (h_pair extra header_state).
Definition gate_env extra direct := [constructor_at extra direct; family].
Definition q extra := fst (q_pair (gate_state extra)).
Definition h extra := fst (h_pair extra (gate_state extra)).
Definition xs extra := [q extra; h extra].
Definition body extra direct := into direct pv (local_expr (q extra)).
Definition post extra := snd (h_pair extra (gate_state extra)).

Lemma verified_stages k extra direct :
  let fuel := 3 + k in
  let st := stats extra direct in
  let t := checked extra direct in
  let env := gate_env extra direct in
  open_parameters 1 fuel [] [] start (decl_type family) =
    Accept ([p],EPi idx BDefault prop prop,snd p_pair) /\
  check_inductive_types [spec extra direct] fuel [] [] [p] None (snd p_pair) =
    Accept ([t],header_state) /\
  derived_inductive st t = family /\
  check_all_ctors [t] fuel [family] [] st header_state =
    Accept ([constructor_at extra direct],gate_state extra) /\
  apply_parameters [p] fuel env [] (gate_state extra) (decl_type (constructor_at extra direct)) =
    Accept (fields extra direct pv pv) /\
  open_telescope fuel fuel env [] (gate_state extra) (fields extra direct pv pv) =
    Accept (xs extra,body extra direct,post extra) /\
  valid_ind_app st (body extra direct) = Some 0 /\
  filter (data_field fuel env [] (post extra)) (xs extra) =
    (if extra then [q extra; h extra] else [q extra]) /\
  large_elimination fuel env [] st (gate_state extra) = Accept (answer extra direct).
Proof. destruct extra, direct; repeat split; reflexivity. Qed.

Lemma index_criterion k extra direct b :
  large_elimination (3 + k) (gate_env extra direct) [] (stats extra direct) (gate_state extra) =
    Accept b ->
  let data := if extra then [q extra; h extra] else [q extra] in
  (b = true <-> incl (local_exprs data) [if direct then local_expr (q extra) else pv]) /\
  (b = true -> length data <= 1).
Proof.
  intro gate.
  destruct (verified_stages k extra direct) as [params [_ [_ [_ [a [o [v [data _]]]]]]]].
  pose proof (params_numbered params) as numbered_params.
  assert (le : ist_next (snd p_pair) <= ist_next (gate_state extra)) by
    (change (1 <= 4); lia).
  pose proof (@gate_indices (3+k) (gate_env extra direct) [] (stats extra direct)
    (gate_state extra) (checked extra direct) (constructor_at extra direct) b _ _ _ _ 0
    start (snd p_pair) eq_refl eq_refl eq_refl a o numbered_params le v gate) as r.
  cbv zeta in r. rewrite data in r. exact r.
Qed.

Corollary two_data k direct :
  large_elimination (3 + k) (gate_env true direct) [] (stats true direct) (gate_state true) <>
    Accept true.
Proof.
  intro gate. pose proof (proj2 (@index_criterion k true direct true gate) eq_refl) as bad.
  change (2 <= 1) in bad. lia.
Qed.
End Example.

Print Assumptions marker_inj.
Print Assumptions numbered_nil.
Print Assumptions numbered_cons.
Print Assumptions telescope_numbered.
Print Assumptions params_numbered.
Print Assumptions numbered_disjoint.
Print Assumptions distinct_filter.
Print Assumptions numbered_distinct.
Print Assumptions list_locals.
Print Assumptions valid_spine.
Print Assumptions data_exact.
Print Assumptions all_data.
Print Assumptions gate_indices.
Print Assumptions Example.short_fuel.
Print Assumptions Example.roundtrip.
Print Assumptions Example.verified_stages.
Print Assumptions Example.index_criterion.
Print Assumptions Example.two_data.
