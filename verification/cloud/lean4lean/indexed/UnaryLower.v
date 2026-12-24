(** Disjoint discrepancies around a fixed rejected expression force
    every probe, even on adaptive transcripts. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel OriginAxis ZeroFace ZeroFaceLive AxisPrefix
  AxisPrefixDetect AxisPrefixNormal HiddenModel HiddenCount HiddenSolve.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.

Definition x := VLParam 0.
Definition one := VLSucc VLZero.
Definition two := VLSucc one.

Definition bad (deep:bool) :=
  if deep then VLMax one (VLIMax two x) else VLIMax (VLSucc x) x.
Definition other (deep:bool) i :=
  if deep then match i with
    | 0 => VLMax two x
    | 1 => VLMax one x
    | _ => VLSucc x end
  else match i with 0 => VLSucc x | _ => x end.
Definition cap (deep:bool) := if deep then 2 else 1.

Lemma rejects deep :
  vlevel_wf 1 (bad deep) /\ depth (bad deep) = cap deep /\ recognize 1 (bad deep) = false.
Proof. destruct deep;repeat split;cbn;lia. Qed.

Lemma accepts deep i :
  vlevel_wf 1 (other deep i) /\ depth (other deep i) <= cap deep /\
  recognize 1 (other deep i) = true.
Proof. destruct deep,i as [|[|i]];repeat split;cbn;lia. Qed.

Lemma region deep i xs : i <= cap deep -> val xs (other deep i) <> val xs (bad deep) ->
  Nat.min (nth 0 xs 0) (cap deep) = i.
Proof.
  destruct deep,i as [|[|i]];unfold other,bad,x,two,one,cap;cbn [vlevel_eval];
    unfold vlevel_imax_nat;destruct (nth 0 xs 0) as [|[|j]];cbn beta iota zeta;intros;lia.
Qed.

Lemma differs deep d n (t:machine n) :
  cap deep <= d -> solves_at 1 d t -> forall i, run t (other deep i) <> run t (bad deep).
Proof.
  intros dep ok i.
  destruct (rejects deep) as (wf & dep1 & no).
  destruct (accepts deep i) as (wf' & dep2 & yes).
  rewrite (ok _ wf ltac:(lia)),(ok _ wf' ltac:(lia)),yes,no. discriminate.
Qed.

Theorem necessity deep d h n (t:machine n) :
  cap deep <= d -> limited h t -> solves_at 1 d t -> S (cap deep) <= n /\ cap deep <= h.
Proof.
  intros dep low ok.
  pose proof (@differs deep _ _ t dep ok) as diff. split.
  - refine (@count (bad deep) (other deep) (S (cap deep)) _ n t (fun i _ => diff i)).
    intros i j xs il jl di dj.
    exact (eq_trans (eq_sym (@region deep i xs ltac:(lia) di)) (@region deep j xs ltac:(lia) dj)).
  - destruct (separate (diff (cap deep))) as [xs [m ne]].
    pose proof (@region deep _ xs (le_n _) ne). pose proof (asks low m 0). lia.
Qed.

Print Assumptions rejects.
Print Assumptions accepts.
Print Assumptions region.
Print Assumptions differs.
Print Assumptions necessity.
