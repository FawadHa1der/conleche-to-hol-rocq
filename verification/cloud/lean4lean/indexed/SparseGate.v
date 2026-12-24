(** Exponentially many disjoint changes to one hidden output.
    An input copy in every output hides all conflicting assignments
    and all partial information about failed clauses. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum HiddenModel HiddenCount HiddenSolve SharedCNF.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.

Definition word := list bool.
Definition bits (w:word) (i:nat) := nth i w false.
Definition pattern w := map (fun i => [(i,bits w i)]) (seq 0 (length w)).
Definition baseline d := VLMax (VLSucc VLZero) (input d).
Definition changed w := VLMax (baseline (length w)) (gates (pattern w)).
Definition world_at d v := world (fun _ => input d) (fun _ => d+d) [(nameF,v)].

Lemma pattern_scope w : scoped (length w) (pattern w).
Proof.
  intros c inside l m. apply in_map_iff in inside. destruct inside as [i [<- hit]].
  apply in_seq in hit. destruct m as [<-|[]]. cbn. lia.
Qed.

Lemma matches p w :
  holds p (pattern w) <-> forall i, i < length w -> p i = bits w i.
Proof.
  split.
  - intros sat i lt.
    assert (hit : In [(i,bits w i)] (pattern w)).
    { unfold pattern. apply in_map_iff. exists i. split;[reflexivity|apply in_seq;lia]. }
    destruct (sat _ hit) as [l [[<-|[]] h]]. exact h.
  - intros ok c inside. apply in_map_iff in inside. destruct inside as [i [<- hit]].
    apply in_seq in hit. exists (i,bits w i). split;[now left|cbn [fst snd];apply ok;lia].
Qed.

Lemma base d : vlevel_wf (arity d) (baseline d) /\ depth (baseline d) = 1 /\
    val [] (input d) = 0 /\ depth (input d) = 0.
Proof.
  assert (a : val [] (input d) = 0 /\ depth (input d) = 0).
  { induction d as [|d [v w]];[now split|].
    cbn [input depth vlevel_eval]. rewrite v,w. now split. }
  split;[exact (conj I (input_wf d))|].
  split;[cbn [baseline depth];rewrite (proj2 a);reflexivity|exact a].
Qed.

Lemma alternative w :
  vlevel_wf (arity (length w)) (changed w) /\ depth (changed w) = 1.
Proof.
  split.
  - exact (conj (proj1 (base _)) (proj2 (output_wf (@pattern_scope w)))).
  - cbn [changed depth]. rewrite (proj1 (proj2 (base (length w)))),gates_depth. reflexivity.
Qed.

Lemma installation d v : vlevel_wf (arity d) v ->
  valid (fun _ => input d) (fun _ => d+d) [(nameF,v)].
Proof.
  intro wf. split.
  - cbn. repeat constructor;cbn;intuition discriminate.
  - intros n z [eq|[]]. injection eq as <- <-. exact (conj (input_wf d) wf).
Qed.

Lemma below d : ~at_number (world_at d (baseline d)) 2 /\
    ~collapsed (world_at d (baseline d)).
Proof.
  pose proof (installation (proj1 (base d))) as ok.
  assert (no : ~crosses (fun _ => input d) [(nameF,baseline d)] 1).
  { intros [n [v [xs [[eq|[]] hit]]]]. injection eq as <- <-.
    unfold leap,baseline in hit. cbn [vlevel_eval] in hit. lia. }
  unfold world_at. rewrite (rank_exact ok),(collapse_exact ok).
  unfold totalb. rewrite andb_true_iff,(all_spec ok).
  split;[intro h;apply no,h;lia|intros [all _];apply no,all].
Qed.

Theorem above w : at_number (world_at (length w) (changed w)) 2 /\
    collapsed (world_at (length w) (changed w)).
Proof.
  pose proof (installation (proj1 (alternative w))) as ok.
  pose proof (@pattern_scope w) as sc.
  assert (sat : holds (bits w) (pattern w)) by (apply matches;auto).
  assert (cross : forall b, crosses (fun _ => input (length w)) [(nameF,changed w)] b).
  { intros [|b].
    - exists nameF,(changed w),[]. split;[now left|].
      pose proof (proj1 (proj2 (proj2 (base (length w))))) as z.
      unfold leap,changed,baseline. cbn [vlevel_eval]. lia.
    - exists nameF,(changed w),(encode (length w) (bits w) (S (S b))). split;[now left|].
      pose proof (signal (S (S b)) sc sat).
      pose proof (@cheap (length w) (bits w) (S (S b)) (length w) (le_n _)).
      unfold leap,changed. cbn [vlevel_eval]. lia. }
  unfold world_at. rewrite (rank_exact ok),(collapse_exact ok). unfold totalb.
  rewrite andb_true_iff,(all_spec ok),(escape_spec ok). split;[auto|split;[exact cross|]].
  exists nameF,(changed w),(encode (length w) (bits w) 3). split;[now left|].
  pose proof (signal 3 sc sat). pose proof (@cheap (length w) (bits w) 3 (length w) (le_n _)).
  unfold gap. rewrite (proj2 (alternative w)). unfold changed. cbn [vlevel_eval]. lia.
Qed.

Definition read_word d xs := map (decode xs) (seq 0 d).

Theorem reveal w xs : val xs (changed w) <> val xs (baseline (length w)) ->
  read_word (length w) xs = w.
Proof.
  intro diff. assert (gt : val xs (input (length w)) < val xs (gates (pattern w))).
  { unfold changed,baseline in diff. cbn [vlevel_eval] in diff. lia. }
  pose proof (proj1 (matches _ _) (extract (@pattern_scope w) gt)) as answers.
  unfold read_word. apply nth_ext with (d:=false) (d':=false).
  - now rewrite length_map,length_seq.
  - intros i lt. rewrite length_map,length_seq in lt.
    assert (ok : i < length (map (decode xs) (seq 0 (length w)))) by now rewrite length_map,length_seq.
    rewrite (nth_indep _ _ (decode xs 0) ok),map_nth,seq_nth by assumption. apply answers,lt.
Qed.

Lemma low_gate d f xs : scoped d f -> nth 0 xs 0 <= 1 ->
  val xs (gates f) <= val xs (baseline d).
Proof.
  induction f as [|c f ih];intros sc h.
  - change (nth 0 xs 0 <= Nat.max 1 (val xs (input d))). lia.
  - specialize (ih (fun l m => sc l (or_intror m)) h).
    pose proof (disj_le xs (sc c (or_introl eq_refl))) as small.
    unfold baseline in *. cbn [gates vlevel_eval] in *. unfold vlevel_imax_nat.
    destruct (val xs (disj c));lia.
Qed.

Lemma low w xs : nth 0 xs 0 <= 1 -> val xs (changed w) = val xs (baseline (length w)).
Proof.
  intro cap. unfold changed. cbn [vlevel_eval]. apply Nat.max_l.
  exact (low_gate (@pattern_scope w) cap).
Qed.

Lemma detect w : 1 < val (encode (length w) (bits w) 2) (changed w).
Proof.
  pose proof (signal 2 (@pattern_scope w) (proj2 (matches (bits w) w) (fun i h => eq_refl))) as hit.
  unfold changed. cbn [vlevel_eval]. lia.
Qed.

Lemma absent d p : val (encode d p 2) (baseline d) = 1.
Proof.
  pose proof (@cheap d p 2 d (le_n _)) as small. unfold baseline. cbn [vlevel_eval]. lia.
Qed.

Print Assumptions pattern_scope.
Print Assumptions matches.
Print Assumptions base.
Print Assumptions alternative.
Print Assumptions installation.
Print Assumptions below.
Print Assumptions above.
Print Assumptions reveal.
Print Assumptions low_gate.
Print Assumptions low.
Print Assumptions detect.
Print Assumptions absent.
