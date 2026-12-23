(** Recover the actual gate call made by successful generation.
    Opening the constructor twice consumes disjoint ranges of IDs.
    The first result is checked by valid_ind_app. The second is used
    to choose the motive level, in a larger environment. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations InductiveUtils Inductive.
From Joint Require Import Generated Gate Eligible IndexGate.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

(** Count the exact number of names allocated at each stage using
    the checked indices and the generated constructor metadata. *)
Fixpoint index_count (ts : list ind_checked) :=
  match ts with
  | [] => 0
  | t :: rest => length (checked_indices t) + index_count rest
  end.

Fixpoint field_count (ds : list declaration) :=
  match ds with
  | [] => 0
  | d :: rest =>
    match decl_kind_of d with
    | DConstructor info => ctor_num_fields info
    | _ => 0
    end + field_count rest
  end.

Lemma field_count_app a b : field_count (a ++ b) = field_count a + field_count b.
Proof. induction a; cbn; [reflexivity|rewrite IHa; lia]. Qed.

Lemma parameters_length np fuel env ps s ty xs body post :
  open_parameters np fuel env ps s ty = Accept (xs,body,post) -> length xs = np.
Proof.
  revert s ty xs body post. induction np as [|np ih];
    intros s ty xs body post h; [injection h as <- <- <-; reflexivity|].
  cbn [open_parameters] in h.
  apply accepted_bind in h as [e [_ h]]. destruct e; try discriminate.
  apply accepted_bind in h as [a [_ h]].
  destruct (ind_fresh s n b a) as [x r] eqn:f.
  apply accepted_bind in h as [[[ys v] u] [o h]].
  injection h as <- <- <-. cbn. f_equal. eapply ih; exact o.
Qed.

Lemma types_count specs fuel env ps params level s checked post :
  check_inductive_types specs fuel env ps params level s = Accept (checked,post) ->
  map checked_spec checked = specs /\ ist_next post = ist_next s + index_count checked.
Proof.
  revert level s checked post. induction specs as [|d ds ih];
    intros level s checked post h.
  - injection h as <- <-. split; [reflexivity|cbn; lia].
  - cbn [check_inductive_types] in h.
    do 2 (apply accepted_bind in h as [[] [_ h]]).
    apply accepted_bind in h as [ty [_ h]].
    apply accepted_bind in h as [[[xs body] r] [o h]].
    destruct body; try discriminate.
    apply accepted_bind in h as [[] [_ h]].
    apply accepted_bind in h as [[ts w] [tail h]].
    injection h as <- <-.
    destruct (ih _ _ _ _ tail) as [sp count].
    pose proof (proj2 (telescope_numbered o)) as first.
    cbn [map checked_spec index_count checked_indices]. split; [now rewrite sp|lia].
Qed.

Lemma ctors_count cs owner index fuel env ps st s ds post :
  check_ctors cs owner index fuel env ps st s = Accept (ds,post) ->
  ist_next post = ist_next s + field_count ds.
Proof.
  revert index s ds post. induction cs as [|c cs ih]; intros index s ds post h.
  - injection h as <- <-. cbn; lia.
  - cbn [check_ctors] in h.
    do 2 (apply accepted_bind in h as [[] [_ h]]).
    apply accepted_bind in h as [ty [_ h]].
    apply accepted_bind in h as [[[xs body] r] [o h]].
    apply accepted_bind in h as [? [_ h]].
    do 2 (apply accepted_bind in h as [[] [_ h]]).
    apply accepted_bind in h as [[tail w] [t h]].
    injection h as <- <-.
    pose proof (ih _ _ _ _ t) as count.
    pose proof (proj2 (telescope_numbered o)) as first.
    cbn [field_count decl_kind_of ctor_num_fields]. lia.
Qed.

Lemma all_count ts fuel env ps st s ds post :
  check_all_ctors ts fuel env ps st s = Accept (ds,post) ->
  ist_next post = ist_next s + field_count ds.
Proof.
  revert s ds post. induction ts as [|t ts ih]; intros s ds post h.
  - injection h as <- <-. cbn; lia.
  - cbn [check_all_ctors] in h.
    apply accepted_bind in h as [[first r] [a h]].
    apply accepted_bind in h as [[rest w] [b h]].
    injection h as <- <-. rewrite field_count_app.
    pose proof (ctors_count a) as left. pose proof (ih _ _ _ b) as right. lia.
Qed.

Definition generated_names specs :=
  let ns := ind_names (map spec_decl specs) in
  ns ++ all_ctor_names specs ++ map rec_name ns.

Definition headers st := map (derived_inductive st) (stats_types st).
Definition header_env st env := headers st ++ env.

(** The trace witnesses actual calls and their arguments in the two
    environments. Keep the recursor list and the generated constructor
    list visible in the output decomposition. *)
Record trace fuel env ps np specs out st ctx s b : Prop := {
  tr_derive : derive_inductive fuel env ps np specs = Accept out;
  tr_unique : names_unique (generated_names specs) = true;
  tr_specs : map checked_spec (stats_types st) = specs;
  tr_result : forall t ts, stats_types st = t :: ts -> stats_result st = checked_level t;
  tr_arity : length (stats_params st) = np;
  tr_counter : ist_next (stats_state st) = np + index_count (stats_types st);
  tr_params : exists d ds body pend,
    specs = d :: ds /\
    open_parameters np fuel env ps initial_ind_state (decl_type (spec_decl d)) =
      Accept (stats_params st,body,pend) /\
    check_inductive_types specs fuel env ps (stats_params st) None pend =
      Accept (stats_types st,stats_state st) /\
    numbered initial_ind_state (stats_params st) pend /\
    ist_next pend <= ist_next (stats_state st);
  tr_constructors : exists cs recs,
    check_all_ctors (stats_types st) fuel (header_env st env) ps st (stats_state st) =
      Accept (cs,s) /\
    ctx = cs ++ header_env st env /\
    out = recs ++ cs ++ headers st /\
    ist_next s = ist_next (stats_state st) + field_count cs;
  tr_gate : large_elimination fuel ctx ps st s = Accept b
}.

Lemma required b err : require b err = Accept tt -> b = true.
Proof. destruct b; [reflexivity|discriminate]. Qed.

Theorem derive_gate fuel env ps np specs out :
  derive_inductive fuel env ps np specs = Accept out ->
  exists st ctx s b, trace fuel env ps np specs out st ctx s b.
Proof.
  intros ok. destruct specs as [|d ds]; [discriminate|].
  pose proof ok as h. unfold derive_inductive in h.
  apply accepted_bind in h as [[] [unique h]].
  do 3 (apply accepted_bind in h as [[] [_ h]]).
  apply accepted_bind in h as [[[params body] pend] [op h]].
  apply accepted_bind in h as [[ts mid] [types h]].
  destruct ts as [|t ts]; [discriminate|].
  apply accepted_bind in h as [[cs s] [constructors h]].
  apply accepted_bind in h as [b [gate h]].
  do 2 (apply accepted_bind in h as [? [_ h]]).
  match type of h with context [build_motives ?a ?c ?e ?r] =>
    destruct (build_motives a c e r) as [motives later] end.
  apply accepted_bind in h as [[minors finish] [_ h]].
  apply accepted_bind in h as [recs [_ h]].
  injection h as output.
  pose proof (params_numbered op) as numbered_params.
  pose proof (parameters_length op) as arity.
  pose proof (proj2 numbered_params) as n0.
  cbn [initial_ind_state ist_next] in n0.
  destruct (types_count types) as [original n1].
  pose proof (all_count constructors) as n2.
  match type of gate with large_elimination _ ?ctx _ ?st _ = _ =>
    exists st,ctx,s,b end.
  constructor.
  - exact ok.
  - exact (required unique).
  - exact original.
  - intros t' ts' e. injection e as <- <-. reflexivity.
  - exact arity.
  - cbn [stats_state stats_types]. lia.
  - exists d,ds,body,pend. split; [reflexivity|]. split; [exact op|].
    split; [exact types|]. split; [exact numbered_params|cbn [stats_state]; lia].
  - exists cs,recs. split; [exact constructors|]. split; [reflexivity|].
    split; [exact (eq_sym output)|exact n2].
  - exact gate.
Qed.

(** The singleton branch has exactly one original constructor
    opening. Its final state is precisely the state used by the gate. *)
Lemma original_opening fuel ctx ps st s cs post t c :
  spec_ctors (checked_spec t) = [c] ->
  check_all_ctors [t] fuel ctx ps st s = Accept (cs,post) ->
  exists d ty xs body i,
    cs = [d] /\ decl_name d = decl_name c /\
    apply_parameters (stats_params st) fuel ctx ps s (decl_type c) = Accept ty /\
    open_telescope fuel fuel ctx ps s ty = Accept (xs,body,post) /\
    valid_ind_app st body = Some i.
Proof.
  intros just h. cbn [check_all_ctors] in h. rewrite just in h.
  apply accepted_bind in h as [[ds r] [ok h]].
  cbn [bind] in h. injection h as <- <-.
  cbn [check_ctors] in ok.
  do 2 (apply accepted_bind in ok as [[] [_ ok]]).
  apply accepted_bind in ok as [ty [a ok]].
  apply accepted_bind in ok as [[[xs body] w] [o ok]].
  apply accepted_bind in ok as [? [_ ok]].
  apply accepted_bind in ok as [[] [v ok]].
  destruct (valid_ind_app st body) as [i|] eqn:leg; [|discriminate].
  apply accepted_bind in ok as [[] [_ ok]].
  cbn [bind] in ok. injection ok as <- <-.
  eexists. exists ty,xs,body,i.
  split; [reflexivity|]. split; [reflexivity|]. exact (conj a (conj o leg)).
Qed.

Definition owner (t:ind_checked) := decl_name (spec_decl (checked_spec t)).

Lemma owner_distinct t c :
  spec_ctors (checked_spec t) = [c] ->
  names_unique (generated_names [checked_spec t]) = true ->
  name_eqb (owner t) (decl_name c) = false.
Proof.
  intros just. unfold generated_names, ind_names, all_ctor_names.
  cbn [map flat_map List.app]. rewrite just.
  cbn [map List.app names_unique name_mem existsb].
  unfold owner. destruct (name_eqb (decl_name (spec_decl (checked_spec t))) (decl_name c));
    [discriminate|reflexivity].
Qed.

Section Singleton.
Context {fuel env ps np specs out st ctx s b}
  (tr : trace fuel env ps np specs out st ctx s b).
Context {t c} (one : stats_types st = [t]) (just : spec_ctors (checked_spec t) = [c]).

Lemma trace_states : exists pend,
  numbered initial_ind_state (stats_params st) pend /\
  ist_next pend <= ist_next (stats_state st) /\ ist_next (stats_state st) <= ist_next s.
Proof.
  destruct (tr_params tr) as [d [ds [body [pend [_ [_ [_ [p le]]]]]]]].
  destruct (tr_constructors tr) as [cs [recs [_ [_ [_ e]]]]].
  exists pend. split; [exact p|]. split; [exact le|lia].
Qed.

Lemma checked_before :
  exists d ty xs body i,
    ctx = d :: header_env st env /\ decl_name d = decl_name c /\
    apply_parameters (stats_params st) fuel (header_env st env) ps (stats_state st)
      (decl_type c) = Accept ty /\
    open_telescope fuel fuel (header_env st env) ps (stats_state st) ty = Accept (xs,body,s) /\
    valid_ind_app st body = Some i.
Proof.
  destruct (tr_constructors tr) as [cs [recs [checked [pre _]]]].
  rewrite one in checked.
  destruct (original_opening just checked) as [d [ty [xs [body [i [-> rest]]]]]].
  exists d,ty,xs,body,i. exact (conj pre rest).
Qed.

Lemma owner_lookups :
  find_decl (owner t) (header_env st env) = Some (derived_inductive st t) /\
  find_decl (owner t) ctx = Some (derived_inductive st t) /\
  exists data, decl_kind_of (derived_inductive st t) = DInductive data.
Proof.
  assert (pre : find_decl (owner t) (header_env st env) = Some (derived_inductive st t)).
  { unfold header_env, headers. rewrite one. cbn [map List.app find_decl].
    change ((if name_eqb (owner t) (owner t)
      then Some (derived_inductive st t) else find_decl (owner t) env) =
        Some (derived_inductive st t)).
    now rewrite name_eqb_refl. }
  split; [exact pre|]. split; [|eexists; reflexivity].
  destruct checked_before as [d [ty [xs [body [i [-> [nm _]]]]]]].
  pose proof (tr_unique tr) as unique. rewrite <- (tr_specs tr), one in unique.
  cbn [find_decl]. rewrite nm, (owner_distinct just unique). exact pre.
Qed.

Definition criterion fuel ctx ps st t b xs body post :=
  let data := filter (data_field fuel ctx ps post) xs in
  (b = true <-> incl (local_exprs data) (ind_app_indices st body)) /\
  (b = true -> length data <= length (checked_indices t)).

Theorem singleton_indices : level_never_zero (stats_result st) = false ->
  exists ty xs body post,
    apply_parameters (stats_params st) fuel ctx ps s (decl_type c) = Accept ty /\
    open_telescope fuel fuel ctx ps s ty = Accept (xs,body,post) /\
    Forall (resolved fuel ctx ps post) xs /\
    (forall j, valid_ind_app st body = Some j -> criterion fuel ctx ps st t b xs body post).
Proof.
  intro low. pose proof (tr_gate tr) as gate.
  destruct (proj1 (@singleton_exact fuel ctx ps st s t c b low one just) gate)
    as [ty [xs [body [post [a [o [done _]]]]]]].
  destruct trace_states as [pend [params le]].
  exists ty,xs,body,post. split; [exact a|]. split; [exact o|]. split; [exact done|].
  intros j valid. exact (@gate_indices fuel ctx ps st s t c b ty xs body post j
    initial_ind_state pend low one just a o params ltac:(lia) valid gate).
Qed.
End Singleton.

Lemma trace_one fuel env ps np d out st ctx s b :
  trace fuel env ps np [d] out st ctx s b ->
  exists t, stats_types st = [t] /\ checked_spec t = d.
Proof.
  intro tr. pose proof (tr_specs tr) as h.
  destruct (stats_types st) as [|t [|u ts]]; try discriminate.
  injection h as h. now exists t.
Qed.

(** A singleton source spec suffices. In the always-positive branch
    there is no second constructor opening. In the remaining branch
    only validation of the reopened result is still conditional. *)
Theorem singleton_gate fuel env ps np d c out :
  derive_inductive fuel env ps np [Build_ind_spec d [c]] = Accept out ->
  exists st ctx s b t,
    trace fuel env ps np [Build_ind_spec d [c]] out st ctx s b /\
    stats_types st = [t] /\ checked_spec t = Build_ind_spec d [c] /\
    (((forall rho, 0 < level_eval rho (checked_level t)) /\ b = true) \/
     (exists ty xs body post,
       apply_parameters (stats_params st) fuel ctx ps s (decl_type c) = Accept ty /\
       open_telescope fuel fuel ctx ps s ty = Accept (xs,body,post) /\
       Forall (resolved fuel ctx ps post) xs /\
       (forall j, valid_ind_app st body = Some j -> criterion fuel ctx ps st t b xs body post))).
Proof.
  intro ok. destruct (derive_gate ok) as [st [ctx [s [b tr]]]].
  destruct (trace_one tr) as [t [one same]].
  exists st,ctx,s,b,t. split; [exact tr|]. split; [exact one|]. split; [exact same|].
  destruct (level_never_zero (stats_result st)) eqn:low.
  - left. split.
    + apply never_zero_exact. rewrite <- (tr_result tr one). exact low.
    + pose proof (tr_gate tr) as g. unfold large_elimination in g. rewrite low in g. congruence.
  - right. exact (singleton_indices tr one ltac:(rewrite same; reflexivity) low).
Qed.

(** Unpack the constructor-count check used by prepare_inductive.
    No consistency hypothesis on the supplied metadata is needed. *)
Lemma prepare_one env d c recs p :
  prepare_inductive env [d] [c] recs = Accept p ->
  exists i, decl_kind_of d = DInductive i /\
    p = (decl_params d,ind_num_params i,[Build_ind_spec d [c]]).
Proof.
  unfold prepare_inductive. destruct (decl_kind_of d) eqn:kind; try discriminate.
  intro h. do 3 (apply accepted_bind in h as [[] [_ h]]).
  apply accepted_bind in h as [specs [g h]].
  apply accepted_bind in h as [[] [count h]].
  apply required in count. apply andb_true_iff in count as [len _]. apply Nat.eqb_eq in len.
  cbn [gather_specs] in g. rewrite kind in g.
  apply accepted_bind in g as [cs [a g]].
  cbn [bind] in g. injection g as <-.
  unfold all_ctor_names in len. cbn [flat_map spec_ctors] in len.
  rewrite app_nil_r, length_map in len.
  destruct cs as [|f [|z cs]]; try discriminate.
  match type of a with gather_ctors ?ns _ = _ =>
    destruct ns as [|n tail_names] eqn:ctors; [discriminate|] end.
  cbn [gather_ctors find_decl] in a.
  destruct (name_eqb n (decl_name c)); [|discriminate].
  destruct (decl_kind_of c); try discriminate.
  apply accepted_bind in a as [rest [_ a]]. injection a as <- _.
  injection h as <-. eexists; split; reflexivity.
Qed.

Theorem admit_one fuel env d c recs next :
  admit_inductive fuel env [d] [c] recs = Accept next ->
  exists i out,
    decl_kind_of d = DInductive i /\
    derive_inductive fuel env (decl_params d) (ind_num_params i)
      [Build_ind_spec d [c]] = Accept out /\
    verify_members ([d] ++ [c] ++ recs) out = Accept tt /\
    next = out ++ env.
Proof.
  unfold admit_inductive. intro h. apply accepted_bind in h as [p [prep h]].
  destruct (prepare_one prep) as [i [kind ->]].
  apply accepted_bind in h as [[] [_ h]].
  apply accepted_bind in h as [out [gen h]].
  apply accepted_bind in h as [[] [verified h]].
  injection h as <-. exists i,out. auto.
Qed.

Print Assumptions field_count_app.
Print Assumptions parameters_length.
Print Assumptions types_count.
Print Assumptions ctors_count.
Print Assumptions all_count.
Print Assumptions required.
Print Assumptions derive_gate.
Print Assumptions original_opening.
Print Assumptions owner_distinct.
Print Assumptions trace_states.
Print Assumptions checked_before.
Print Assumptions owner_lookups.
Print Assumptions singleton_indices.
Print Assumptions trace_one.
Print Assumptions singleton_gate.
Print Assumptions prepare_one.
Print Assumptions admit_one.
