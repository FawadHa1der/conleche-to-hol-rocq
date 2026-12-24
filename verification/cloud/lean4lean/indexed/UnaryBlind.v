(** A depth-independent algorithm for arbitrary arity. Replace the
    upper bound on depth by the actual origin value. A spurious offset
    due to a high hidden constant forces the second board to fail. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel OriginAxis ZeroFace ZeroFaceLive AxisPrefix
  AxisPrefixDetect AxisPrefixNormal HiddenModel HiddenCount HiddenSolve.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import AxisPrefixRow HiddenBoard.

Definition unit_bound U v := forall i, i < U -> val (ray i 1) v <= S (val [] v).
Definition candidate U v b :=
  let c := val [] v in prepare c c b (answers c U v).

Lemma candidate_big U v i : i < U ->
  1 <= nth i (candidate U v (S (val [] v))) 0.
Proof.
  intro lt. unfold candidate,prepare,answers. rewrite map_map.
  set (f := fun k => digit (val [] v) (val [] v) (S (val [] v))
    (val (ray k (high (val [] v))) v)).
  assert (a : i < length (map f (seq 0 U))) by now rewrite length_map,length_seq.
  rewrite (nth_indep _ _ (f 0) a),map_nth,seq_nth by assumption.
  unfold f,digit. destruct (_ <=? _);lia.
Qed.

Lemma validated U v : vlevel_wf U v ->
  (val (candidate U v (S (val [] v))) v <= S (val [] v) \/ recognize U v = true) ->
  unit_bound U v.
Proof.
  intros wf [bounded|ok] i lt.
  - eapply Nat.le_trans;[|exact bounded]. exact (@under U v i _ _ wf (candidate_big v lt)).
  - apply (proj1 (detect wf)) in ok.
    destruct (Nat.lt_ge_cases (val [] v) (val (ray i 1) v)) as [gt|le];[|lia].
    destruct (ok _ gt) as (j & t & _ & cap & e & _).
    rewrite ray_at in e. destruct (j =? i);lia.
Qed.

Lemma safe_digit U v i b : unit_bound U v -> i < U ->
  let c := val [] v in
  digit c c b (val (ray i (high c)) v) = allowance v b i.
Proof.
  intros bound lt. specialize (bound i lt). cbv zeta. unfold digit,allowance.
  destruct (live v i) eqn:l.
  - pose proof (@dominates v i l (ray i (high (val [] v)))) as big.
    pose proof (@dominates v i l (ray i (height v))) as small.
    rewrite ray_at,Nat.eqb_refl in big,small.
    destruct (tall_bound v v i) as [cap [_ pos]]. fold (height v) in cap,pos.
    assert (p : 0 < high (val [] v)) by (unfold high;lia).
    pose proof (@project i v (high (val [] v)) (height v) p pos).
    pose proof (@project i v (height v) (high (val [] v)) pos p).
    rewrite (proj2 (Nat.leb_le _ _) big). unfold offset,high in *. lia.
  - rewrite (@stationary v i l).
    destruct (Nat.leb_spec (high (val [] v)) (val [] v));[unfold high in *;lia|reflexivity].
Qed.

Lemma certified U v b : unit_bound U v -> candidate U v b = board U v b.
Proof.
  intro bound. unfold candidate,prepare,answers,board. rewrite map_map.
  apply map_ext_in. intros i m. apply in_seq in m. exact (@safe_digit U v i b bound ltac:(lia)).
Qed.

Definition finish c rs : machine 2 :=
  query (prepare c c c rs) (fun x =>
    query (prepare c c (S c) rs) (fun y =>
      stop ((x <=? c) && (y <=? S c)))).
Definition blind U : machine (S (U+2)) :=
  query [] (fun c => gather c U (finish c)).

Theorem correct U v : vlevel_wf U v -> run (blind U) v = recognize U v.
Proof.
  intro wf. unfold blind. cbn [run]. rewrite inputs.
  change (((val (candidate U v (val [] v)) v <=? val [] v) &&
    (val (candidate U v (S (val [] v))) v <=? S (val [] v))) = recognize U v).
  destruct (Nat.leb_spec (val (candidate U v (S (val [] v))) v) (S (val [] v))) as [ok|fail].
  - pose proof (@validated U v wf (or_introl ok)) as safe.
    rewrite (certified _ safe) in ok. rewrite (certified _ safe).
    unfold recognize,fits. now rewrite (proj2 (Nat.leb_le _ _) ok).
  - rewrite andb_false_r. destruct (recognize U v) eqn:ok;[|reflexivity].
    pose proof (@validated U v wf (or_intror ok)) as safe.
    apply andb_true_iff in ok as [_ le]. unfold fits in le. apply Nat.leb_le in le.
    rewrite (certified _ safe) in fail. lia.
Qed.

Lemma suffix U c : limited (S (S c)) (gather c U (finish c)).
Proof.
  apply gather_bound. intro rs. split.
  - apply (@prepare_bound c _ _ rs);lia.
  - intro r. split;[apply (@prepare_bound c _ _ rs);lia|intros;exact I].
Qed.

Theorem actual U v xs : In xs (transcript (blind U) v) ->
  forall i, nth i xs 0 <= S (S (val [] v)).
Proof.
  intros [<-|m] i.
  - destruct i;cbn;lia.
  - exact (asks (suffix U (val [] v)) m i).
Qed.

Print Assumptions candidate_big.
Print Assumptions validated.
Print Assumptions safe_digit.
Print Assumptions certified.
Print Assumptions correct.
Print Assumptions suffix.
Print Assumptions actual.
