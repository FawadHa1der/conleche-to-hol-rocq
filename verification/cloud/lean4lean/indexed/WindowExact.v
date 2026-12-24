(** Exact number of active pairs in the signal-sharing window.
    A support has three independent blocks in decreasing index order.
    Count active bits in each block over their Cartesian product. *)
From Stdlib Require Import List Arith Lia Bool.
From Joint Require Import SparseGate SparseQueries SupportWeight WinnerFocus WinnerCount WindowCount.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition mass ws := length (flat_map pairs ws).
Definition join (us vs:list word) :=
  flat_map (fun u => map (app u) vs) us.

Lemma mass_app us vs : mass (us ++ vs) = mass us + mass vs.
Proof. unfold mass. now rewrite flat_map_app,length_app. Qed.

Lemma mass_cons u vs : mass (u :: vs) = weight u + mass vs.
Proof.
  unfold mass. cbn [flat_map]. rewrite length_app. unfold pairs.
  now rewrite length_map,number.
Qed.

Lemma weight_app (u v:word) : weight (u ++ v) = weight u + weight v.
Proof. induction u as [|[|] u ih];cbn [app weight];lia. Qed.

Lemma mass_prefix u vs :
  mass (map (app u) vs) = weight u * length vs + mass vs.
Proof.
  induction vs as [|v vs ih];[cbn;lia|].
  cbn [map length]. rewrite !mass_cons,weight_app,ih. nia.
Qed.

Lemma length_join us vs : length (join us vs) = length us * length vs.
Proof.
  unfold join. induction us as [|u us ih];[reflexivity|].
  cbn [flat_map length]. rewrite length_app,length_map,ih. reflexivity.
Qed.

Lemma mass_join us vs :
  mass (join us vs) = mass us * length vs + length us * mass vs.
Proof.
  unfold join. induction us as [|u us ih];[reflexivity|].
  cbn [flat_map length]. rewrite mass_app,mass_prefix,mass_cons,ih. unfold word in *. nia.
Qed.

Lemma joined w us vs :
  In w (join us vs) <-> exists u v, In u us /\ In v vs /\ w = u ++ v.
Proof.
  unfold join. rewrite in_flat_map. split.
  - intros [u [m hit]]. apply in_map_iff in hit as [v [<- n]]. now exists u,v.
  - intros [u [v [m [n ->]]]]. exists u. split;[exact m|now apply in_map].
Qed.

Lemma split_first (u v:word) d : length u = d -> firstn d (u ++ v) = u.
Proof.
  intro eq. rewrite firstn_app,eq,Nat.sub_diag,firstn_all2 by lia.
  cbn. now rewrite app_nil_r.
Qed.

Lemma join_unique us vs d : NoDup us -> NoDup vs ->
  (forall w, In w us -> length w = d) -> NoDup (join us vs).
Proof.
  intros left right. induction left as [|u us free nd ih];intro len;[constructor|].
  change (NoDup (map (app u) vs ++ join us vs)). apply NoDup_app.
  - clear ih len. induction right as [|v vs fresh dis rec];[constructor|].
    cbn [map]. constructor;[|exact rec].
    intro m. apply in_map_iff in m as [x [eq hit]].
    apply app_inv_head in eq. now subst x.
  - apply ih. intros w m. apply len. now right.
  - intros p a b. apply in_map_iff in a as [v [<- _]].
    apply joined in b as [w [x [m [_ eq]]]].
    apply (f_equal (firstn d)) in eq. rewrite !split_first in eq by (apply len;now (left + right)).
    subst w. contradiction.
Qed.

Definition omit_word b d :=
  remove (list_eq_dec Bool.bool_dec) (repeat b d) (words d).

Lemma retained b d w : In w (omit_word b d) <->
  length w = d /\ w <> repeat b d.
Proof.
  unfold omit_word. rewrite <-lengths. split;[apply in_remove|].
  intros [m neq]. now apply in_in_remove.
Qed.

Lemma erased b d :
  NoDup (omit_word b d) /\ S (length (omit_word b d)) = 2^d /\
  weight (repeat b d) + mass (omit_word b d) = d * 2^(d-1).
Proof.
  assert (m : In (repeat b d) (words d)) by (apply lengths,repeat_length).
  destruct (in_split _ _ m) as [l [r split]].
  pose proof (SparseQueries.distinct d) as unique. rewrite split in unique.
  apply NoDup_remove in unique as [nd fresh].
  assert (eq : omit_word b d = l ++ r).
  { unfold omit_word. rewrite split,remove_app,remove_cons,<-remove_app.
    now apply notin_remove. }
  rewrite eq. split;[exact nd|]. split.
  - rewrite <-SparseQueries.count,split,!length_app. cbn [length]. lia.
  - rewrite <-WinnerCount.count. change (weight (repeat b d) + mass (l++r) = mass (words d)).
    rewrite split,!mass_app,mass_cons. lia.
Qed.

Lemma repeat_weight b d : weight (repeat b d) = if b then d else 0.
Proof. induction d;destruct b;cbn [repeat weight] in *;auto. Qed.

Definition choices d := 2^d - 1.

Lemma block b d :
  length (omit_word b d) = choices d /\
  2 * mass (omit_word b d) = d * (if b then choices d - 1 else choices d + 1).
Proof.
  destruct (erased b d) as [_ [len total]]. rewrite repeat_weight in total.
  unfold choices. split;[lia|]. destruct d as [|d].
  - cbn [Nat.mul] in *. lia.
  - replace (S d-1) with d in total by lia.
    rewrite Nat.pow_succ_r in len |- * by lia. destruct b;nia.
Qed.

Print Assumptions mass_app.
Print Assumptions mass_cons.
Print Assumptions weight_app.
Print Assumptions mass_prefix.
Print Assumptions length_join.
Print Assumptions mass_join.
Print Assumptions joined.
Print Assumptions split_first.
Print Assumptions join_unique.
Print Assumptions retained.
Print Assumptions erased.
Print Assumptions repeat_weight.
Print Assumptions block.
