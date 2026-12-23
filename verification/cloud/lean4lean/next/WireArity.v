(** Recover the submitted recursor from successful verification.
    Parameter names may be renamed by the comparison. Their number
    and the number of indices must agree for one and the same record. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations InductiveUtils Inductive.
From Joint Require Import Generated GateTrace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

(** The generated head survives each successful comparison until a
    source declaration with its name is reached. *)
Lemma verified_head sources r rest :
  verify_members sources (r :: rest) = Accept tt ->
  exists a, In a sources /\ verify_member_metadata a r = Accept tt.
Proof.
  revert rest. induction sources as [|d ds ih]; intros rest h; [discriminate|].
  cbn [verify_members find_decl] in h.
  destruct (name_eqb (decl_name d) (decl_name r)) eqn:e.
  - apply accepted_bind in h as [[] [ok _]]. exists d. split; [now left|exact ok].
  - destruct (find_decl (decl_name d) rest); [|discriminate].
    apply accepted_bind in h as [[] [_ h]].
    assert (skip : name_eqb (decl_name r) (decl_name d) = false).
    { destruct (name_eqb (decl_name r) (decl_name d)) eqn:f; [|reflexivity].
      apply name_eqb_eq in f. rewrite f, name_eqb_refl in e. discriminate. }
    cbn [filter] in h. rewrite skip in h. cbn [negb] in h.
    destruct (ih _ h) as [a [i ok]]. exists a. split; [now right|exact ok].
Qed.

Lemma verified_rec a r meta :
  decl_kind_of r = DRecursor meta ->
  verify_member_metadata a r = Accept tt ->
  exists m, decl_kind_of a = DRecursor m /\ decl_name a = decl_name r /\
    length (decl_params a) = length (decl_params r) /\ rec_num_indices m = rec_num_indices meta.
Proof.
  intros kind h. unfold verify_member_metadata in h. rewrite kind in h.
  destruct (decl_kind_of a) eqn:source;
    try solve [apply accepted_bind in h as [[] [_ h]]; discriminate].
  unfold verify_rec_metadata in h. rewrite source, kind in h.
  apply accepted_bind in h as [[] [arity h]].
  apply accepted_bind in h as [[] [name h]].
  apply accepted_bind in h as [[] [_ h]].
  apply required in arity. apply andb_true_iff in arity as [_ arity].
  apply required in name. apply name_eqb_eq in name.
  apply required in h. unfold recursor_data_eqb in h.
  repeat rewrite andb_true_iff in h. destruct h as [[[[[[_ indices] _] _] _] _] _].
  eexists. split; [reflexivity|]. split; [exact name|]. split; now apply Nat.eqb_eq.
Qed.

Lemma generated_fresh fuel env ps np d c out :
  derive_inductive fuel env ps np [Build_ind_spec d [c]] = Accept out ->
  decl_name d <> rec_name (decl_name d) /\ decl_name c <> rec_name (decl_name d).
Proof.
  intro h. destruct (derive_gate h) as [st [ctx [s [b tr]]]].
  pose proof (tr_unique tr) as u.
  change (names_unique [decl_name d; decl_name c; rec_name (decl_name d)] = true) in u.
  cbn [names_unique] in u.
  apply andb_true_iff in u as [hd u]. apply andb_true_iff in u as [hc _].
  apply negb_true_iff in hd. apply negb_true_iff in hc.
  split; intro e.
  - apply Bool.diff_false_true. rewrite <- hd. apply name_mem_spec. right. now left.
  - apply Bool.diff_false_true. rewrite <- hc. apply name_mem_spec. now left.
Qed.

Theorem wire_arity fuel env d c recs r rest meta :
  admit_inductive fuel env [d] [c] recs = Accept ((r :: rest) ++ env) ->
  decl_kind_of r = DRecursor meta -> decl_name r = rec_name (decl_name d) ->
  exists a m, In a recs /\ decl_kind_of a = DRecursor m /\ decl_name a = decl_name r /\
    length (decl_params a) = length (decl_params r) /\ rec_num_indices m = rec_num_indices meta.
Proof.
  intros h kind name. destruct (admit_one h) as [i [out [_ [gen [v eq]]]]].
  apply app_inv_tail in eq. subst out.
  destruct (generated_fresh gen) as [hd hc].
  destruct (verified_head v) as [a [member ok]].
  destruct (verified_rec kind ok) as [m [k [e p]]].
  exists a,m. split; [|exact (conj k (conj e p))].
  destruct member as [<-|[<-|member]].
  - exact (False_rect _ (hd (eq_trans e name))).
  - exact (False_rect _ (hc (eq_trans e name))).
  - exact member.
Qed.

Lemma found_removes n ds d :
  find_decl n ds = Some d ->
  length (filter (fun a => negb (name_eqb (decl_name a) n)) ds) < length ds.
Proof.
  induction ds as [|a ds ih]; [discriminate|].
  cbn [find_decl filter]. destruct (name_eqb n (decl_name a)) eqn:h.
  - apply name_eqb_eq in h. subst n. rewrite name_eqb_refl.
    intros _. cbn. apply Nat.lt_succ_r, filter_length_le.
  - intro found. specialize (ih found). destruct (negb _); cbn; lia.
Qed.

Lemma verified_length sources actual :
  verify_members sources actual = Accept tt -> length sources <= length actual.
Proof.
  revert actual. induction sources as [|a xs ih]; intros actual h; [apply Nat.le_0_l|].
  cbn [verify_members] in h. destruct (find_decl (decl_name a) actual) eqn:f; [|discriminate].
  apply accepted_bind in h as [[] [_ rest]].
  exact (Nat.le_lt_trans _ _ _ (ih _ rest) (found_removes f)).
Qed.

Theorem wire_singleton fuel env d c recs r rest meta :
  admit_inductive fuel env [d] [c] recs = Accept ((r :: rest) ++ env) ->
  decl_kind_of r = DRecursor meta -> decl_name r = rec_name (decl_name d) ->
  length rest = 2 ->
  exists a m, recs = [a] /\ decl_kind_of a = DRecursor m /\ decl_name a = decl_name r /\
    length (decl_params a) = length (decl_params r) /\ rec_num_indices m = rec_num_indices meta.
Proof.
  intros h kind name two.
  destruct (wire_arity h kind name) as [a [m [member ok]]].
  exists a,m. split; [|exact ok].
  destruct (admit_one h) as [i [out [_ [_ [v eq]]]]].
  apply app_inv_tail in eq. subst out.
  pose proof (verified_length v) as bound. cbn in bound. rewrite two in bound.
  destruct recs as [|x [|y rest']]; [contradiction| |cbn in bound; lia].
  destruct member as [->|[]]. reflexivity.
Qed.

Print Assumptions verified_head.
Print Assumptions verified_rec.
Print Assumptions generated_fresh.
Print Assumptions wire_arity.
Print Assumptions found_removes.
Print Assumptions verified_length.
Print Assumptions wire_singleton.
