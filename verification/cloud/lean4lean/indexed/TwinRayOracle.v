(** Even arbitrary postprocessing of a fixed list of sampled triples
    needs the same number of points. Knowing all three exact successor
    depths does not improve the worst case at a given maximum depth. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel TwinRay.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition exact_depth U d v := vlevel_wf U v /\ depth v = d.

Fixpoint tower d := match d with 0 => VLZero | S k => VLSucc (tower k) end.
Definition pad d v := VLMax v (VLIMax (tower d) VLZero).

Lemma padding U d v : bounded U d v -> exact_depth U d (pad d v).
Proof.
  intros [h cap]. assert (t : vlevel_wf U (tower d) /\ depth (tower d) = d).
  { clear cap. induction d as [|d [wf eq]];cbn;auto. }
  unfold exact_depth,pad. cbn [vlevel_wf depth]. split;[tauto|lia].
Qed.

Lemma transparent xs d v : vlevel_eval xs (pad d v) = vlevel_eval xs v.
Proof. cbn [pad vlevel_eval vlevel_imax_nat]. apply Nat.max_0_r. Qed.

Definition decides U d i b tests (f:list (nat*nat*nat) -> bool) :=
  forall v j w, exact_depth U d v -> exact_depth U d j -> exact_depth U d w ->
    (f (map (row v j w) tests) = true <-> target i b v j w).

Lemma widen U d i b tests f : decides U d i b tests f ->
  forall v j w, bounded U d v -> bounded U d j -> bounded U d w ->
    (f (map (row v j w) tests) = true <-> target i b v j w).
Proof.
  intros alg v j w hv hj hw.
  pose proof (alg _ _ _ (padding hv) (padding hj) (padding hw)) as answer.
  assert (eq : map (row (pad d v) (pad d j) (pad d w)) tests = map (row v j w) tests).
  { apply map_ext. intro xs. unfold row. now rewrite !transparent. }
  unfold target,vlevel_equiv in *. rewrite eq in answer.
  setoid_rewrite transparent in answer. exact answer.
Qed.

(** A successful pointwise test has exactly the observations of a
    yes-instance. For matching indices take three copies of v.
    For crossed indices substitute rank zero on all three sides. *)
Theorem characterize U d i b tests :
  (exists f, decides U d i b tests f) <-> sufficient U d i b tests.
Proof.
  split.
  - intros [f h] v j w hv hj hw seen.
    apply (proj1 (widen h hv hj hw)).
    rewrite passes_spec in seen. destruct (Bool.bool_dec i b) as [eq|ne].
    + assert (same : map (row v j w) tests = map (row v v v) tests).
      { apply map_ext_in. intros xs m. destruct (seen xs m) as [a [c _]].
        unfold row. now rewrite <- a,<- c. }
      rewrite same. apply (proj2 (widen h hv hv hv)). unfold target,vlevel_equiv. auto.
    + assert (same : map (row v j w) tests = map (row VLZero VLZero VLZero) tests).
      { apply map_ext_in. intros xs m. destruct (seen xs m) as [a [c [bad|z]]];[contradiction|].
        unfold row. now rewrite <- a,<- c,z. }
      assert (hz : bounded U d VLZero) by exact (conj I (Nat.le_0_l _)).
      rewrite same. apply (proj2 (widen h hz hz hz)). unfold target,vlevel_equiv. auto.
  - intro h. exists (forallb (test i b)).
    intros v j w [hv dv] [hj dj] [hw dw].
    assert (scan : forallb (test i b) (map (row v j w) tests) = passes i b tests v j w).
    { clear h. unfold passes. induction tests as [|xs rest ih];cbn;[reflexivity|].
      rewrite ih;auto. }
    rewrite scan. split;[|apply passes_always]. apply h;unfold bounded;split;try assumption;lia.
Qed.

Theorem minimum U d i b :
  (exists f, decides U d i b (suite U d i b) f) /\
  length (suite U d i b) = price U d i b /\
  forall tests f, decides U d i b tests f -> price U d i b <= length tests.
Proof.
  destruct (optimum U d i b) as [works [len best]].
  split;[apply characterize;exact works|]. split;[exact len|].
  intros tests f ok. apply best,characterize. now exists f.
Qed.

Print Assumptions padding.
Print Assumptions transparent.
Print Assumptions widen.
Print Assumptions characterize.
Print Assumptions minimum.
