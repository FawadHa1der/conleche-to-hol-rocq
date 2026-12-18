(** A certificate making pure-constant erasure independent of hidden
    intermediate terms. The union-find in LeanPort processes the tail
    first. Connect every instance to the first semantically equivalent
    one there. Any valid additional edge only links equal representatives
    and therefore cannot change a single index. *)
From Stdlib Require Import List Arith.PeanoNat.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence InjectivityPreservation.
From Joint Require Import StratDecLevel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation LS := (list VLevel).
Local Abbreviation Related := (Forall2 vlevel_equiv).

Fixpoint levels_match (x y : LS) : bool :=
  match x, y with
  | [], [] => true
  | u :: xs, v :: ys => strat_levelb u v && levels_match xs ys
  | _, _ => false
  end.

Lemma levels_match_iff x y : levels_match x y = true <-> Related x y.
Proof.
  revert y. induction x as [|u xs ih]; intros [|v ys]; cbn [levels_match].
  - split; [constructor|reflexivity].
  - split; [discriminate|inversion 1].
  - split; [discriminate|inversion 1].
  - rewrite Bool.andb_true_iff, strat_levelb_iff, ih.
    split; [intros [a b]; constructor; assumption|inversion 1; auto].
Qed.

Fixpoint first_instance (V : list LS) (x : LS) : LS :=
  match V with
  | [] => x
  | a :: rest => if levels_match a x then a else first_instance rest x
  end.

Lemma first_related V x : Related (first_instance V x) x.
Proof.
  induction V as [|a rest ih]; cbn [first_instance].
  - apply Forall2_vlevel_equiv_refl.
  - destruct (levels_match a x) eqn:h; [now apply levels_match_iff|exact ih].
Qed.

Lemma first_present V x : In x V -> In (first_instance V x) V.
Proof.
  induction V as [|a rest ih]; cbn; [tauto|].
  destruct (levels_match a x) eqn:h; [tauto|]. intros [->|hx].
  - rewrite (proj2 (levels_match_iff x x) (Forall2_vlevel_equiv_refl x)) in h.
    discriminate.
  - right. exact (ih hx).
Qed.

Lemma first_agree V x y :
  In x V -> Related x y -> first_instance V x = first_instance V y.
Proof.
  induction V as [|a rest ih]; cbn; [tauto|]. intros hx eq.
  destruct (levels_match a x) eqn:h.
  - pose proof (Forall2_vlevel_equiv_trans (proj1 (levels_match_iff _ _) h) eq) as e.
    now rewrite (proj2 (levels_match_iff _ _) e).
  - destruct (levels_match a y) eqn:g.
    + pose proof (Forall2_vlevel_equiv_trans (proj1 (levels_match_iff _ _) g)
        (Forall2_vlevel_equiv_symm eq)) as e.
      rewrite (proj2 (levels_match_iff _ _) e) in h. discriminate.
    + destruct hx as [->|present]; [|exact (ih present eq)].
      rewrite (proj2 (levels_match_iff _ _) eq) in g. discriminate.
Qed.

Lemma first_prefix M D x :
  In x M -> first_instance (M ++ D) x = first_instance M x.
Proof.
  induction M as [|a M ih]; cbn; [tauto|].
  destruct (levels_match a x) eqn:h; [reflexivity|]. intros [->|hx].
  - rewrite (proj2 (levels_match_iff x x) (Forall2_vlevel_equiv_refl x)) in h.
    discriminate.
  - exact (ih hx).
Qed.

Definition repEdges (V : list LS) := map (fun x => (first_instance V x, x)) V.
Definition ideq (V : list LS) := ac_idx (repEdges V) V.

Lemma repEdges_incl V : incl (edge_endpoints (repEdges V)) V.
Proof.
  intros z hz. unfold edge_endpoints, repEdges in hz.
  apply in_flat_map in hz. destruct hz as [p [hp h]].
  apply in_map_iff in hp. destruct hp as [x [<- hx]].
  cbn in h. destruct h as [<-|[<-|[]]]; [now apply first_present|exact hx].
Qed.

Lemma repEdges_valid {ci U V} :
  ac_verts_valid ci U V -> ac_edges_valid ci U (repEdges V).
Proof.
  intro hv. unfold ac_verts_valid in hv. rewrite Forall_forall in hv.
  apply Forall_forall. intros p hp. apply in_map_iff in hp.
  destruct hp as [x [<- hx]]. cbn.
  destruct (hv _ (first_present hx)) as [wf len].
  exact (conj wf (conj (proj1 (hv _ hx)) (conj len (first_related _ _)))).
Qed.

Lemma repEdges_related V :
  Forall (fun p => Related (fst p) (snd p)) (repEdges V).
Proof.
  apply Forall_forall. intros p hp. apply in_map_iff in hp.
  destruct hp as [x [<- hx]]. apply first_related.
Qed.

Lemma first_fixed V E :
  incl E (repEdges V) ->
  forall x, In x V -> union_find E (first_instance V x) = first_instance V x.
Proof.
  induction E as [|[a b] E ih]; [reflexivity|]. intros sub x hx.
  assert (tail : incl E (repEdges V)) by (intros p hp; apply sub; now right).
  cbn [union_find]. unfold merge_edge. rewrite (ih tail x hx).
  destruct (ls_eqb (first_instance V x) (union_find E b)) eqn:h; [|reflexivity].
  apply ls_eqb_eq in h.
  pose proof (sub _ (or_introl eq_refl)) as head. apply in_map_iff in head.
  destruct head as [w [he hw]]. injection he as <- <-.
  rewrite (ih tail w hw).
  assert (valid : Forall (fun p => Related (fst p) (snd p)) E).
  { apply Forall_forall. intros p hp. exact (proj1 (Forall_forall _ _)
      (repEdges_related V) p (tail p hp)). }
  pose proof (@uf_equiv E valid w) as same. rewrite <- h in same.
  symmetry. apply first_agree; [exact hx|].
  exact (Forall2_vlevel_equiv_trans (Forall2_vlevel_equiv_symm (first_related V x)) same).
Qed.

Lemma uf_rep V x : In x V -> union_find (repEdges V) x = first_instance V x.
Proof.
  intro hx. rewrite <- (@first_fixed V _ (incl_refl (repEdges V)) x hx).
  symmetry. apply uf_edge_eq. apply in_map_iff. exists x. auto.
Qed.

Lemma uf_extra {ci U E V} :
  ac_edges_valid ci U E -> incl (edge_endpoints E) V ->
  forall x, union_find (E ++ repEdges V) x = union_find (repEdges V) x.
Proof.
  intro valid. pose proof (ac_edges_to_equiv valid) as es. clear valid.
  induction es as [|[a b] E eq es ih]; [reflexivity|]. intros sub x.
  assert (tail : incl (edge_endpoints E) V).
  { intros z hz. apply sub. cbn. right. now right. }
  assert (ha : In a V) by (apply sub; cbn; auto).
  assert (hb : In b V) by (apply sub; cbn; auto).
  cbn [app union_find]. unfold merge_edge. rewrite (ih tail x), (ih tail a), (ih tail b).
  rewrite (@uf_rep V a ha), (@uf_rep V b hb), (@first_agree V a b ha eq).
  destruct (ls_eqb (union_find (repEdges V) x) (first_instance V b)) eqn:h.
  - symmetry. now apply ls_eqb_eq.
  - reflexivity.
Qed.

Lemma list_index_prefix M D x :
  In x M -> list_index (M ++ D) x = list_index M x.
Proof.
  induction M as [|a M ih]; cbn; [tauto|]. destruct (ls_eqb a x) eqn:h; [reflexivity|].
  intros [->|hx]; [rewrite ls_eqb_refl in h; discriminate|now rewrite ih].
Qed.

Lemma ideq_incl M D x : In x M -> ideq (M ++ D) x = ideq M x.
Proof.
  intro hx. unfold ideq, ac_idx.
  rewrite (@uf_rep (M ++ D) x (in_or_app _ _ _ (or_introl hx))),
    (@uf_rep M x hx), (@first_prefix M D x hx).
  apply list_index_prefix. now apply first_present.
Qed.

Theorem ac_idx_stable {ci U E M extras} :
  ac_edges_valid ci U E -> ac_verts_valid ci U (M ++ extras) ->
  incl (edge_endpoints E) (M ++ extras) ->
  forall x, In x M ->
  ac_idx (E ++ repEdges (M ++ extras)) (M ++ extras) x = ac_idx (repEdges M) M x.
Proof.
  intros valid _ sub x hx. unfold ac_idx. rewrite (uf_extra valid sub x).
  exact (@ideq_incl M extras x hx).
Qed.

Print Assumptions repEdges_valid.
Print Assumptions repEdges_incl.
Print Assumptions uf_rep.
Print Assumptions ac_idx_stable.
