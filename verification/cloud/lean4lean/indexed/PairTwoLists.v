(** Second-round lists for the cases with no free delayed line,
    an affordable delayed line, or a free but costly marker.
    All outside replies are available before choosing these rows. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel.
From Joint Require Import SparseGate HiddenModel HiddenCount WindowCount SignalRoute
  JointDeepBounds FilterHit.
From Joint Require MarkerCount MarkerSplit PeakMachine PeakStatic DepthRows
  DepthTotal DepthTest JointDeepRows WinnerHeight TripleAsk TriplePack DepthRay.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation val := vlevel_eval.
Local Abbreviation total := PeakMachine.total.
Local Abbreviation answer := PeakStatic.answer.
Local Abbreviation bcut h k := (S (width h k)).

Definition batch := (list (list nat) * (list nat -> bool))%type.
Definition result (b:batch) u := snd b (answer (fst b) u).
Definition fits h k q (b:batch) :=
  S k + length (fst b)<=MarkerSplit.charge h k + 2 /\ WinnerHeight.bounded q (fst b).

Definition bare h k : batch :=
  (map axis (seq 0 (h+k)),existsb (Nat.eqb 0)).
Definition origin : batch := ([[]],fun rs=>hd 1 rs=?0).
Definition rows h k q f :=
  DepthRows.rows h k (h+k) q f (TriplePack.indices k) (MarkerCount.tickets h k).
Definition marked h k q f : batch :=
  ([]::rows h k q f, fun rs=>(hd 1 rs=?0) && existsb (fun z=>z<=?bcut h k) (List.tl rs)).

Lemma bare_fit h k q : 0<h -> 0<k -> bcut h k<=q -> fits h k q (bare h k).
Proof.
  intros pos live cap. unfold fits,bare. cbn [fst]. split.
  - rewrite length_map,length_seq. pose proof (@DepthTotal.room h k pos) as room.
    unfold DepthTest.spare in room. lia.
  - apply Forall_forall. intros x mem. apply in_map_iff in mem as [i [<- _]].
    apply axis_ok;lia.
Qed.

Lemma origin_fit h k q : 0<h -> 0<k -> bcut h k<=q -> fits h k q origin.
Proof.
  intros pos live cap. pose proof (proj1 (@DepthTotal.room h k pos)).
  unfold fits,origin. cbn [fst length]. split;[lia|repeat constructor].
Qed.

Lemma marked_fit h k q f : 0<h -> 0<k -> bcut h k<=q -> fits h k q (marked h k q f).
Proof.
  intros pos live cap. unfold fits,marked,rows. cbn [fst length]. split.
  - pose proof (@DepthRows.price h k (h+k) q f _ _
      (@TriplePack.all_fit h k pos)) as cost.
    unfold TriplePack.indices in *. rewrite length_seq,MarkerCount.count in cost.
    unfold MarkerSplit.charge. lia.
  - constructor;[constructor|]. apply JointDeepRows.rows_ok. exact cap.
Qed.

Lemma bare_read h k u : result (bare h k) u=true <-> axes h k u.
Proof.
  unfold result,bare,answer,axes. cbn [fst snd].
  rewrite existsb_exists,map_map. split.
  - intros [x [mem hit]]. apply in_map_iff in mem as [i [<- m]]. apply in_seq in m.
    exists i. split;[lia|]. apply Nat.eqb_eq in hit. symmetry;assumption.
  - intros [i [lt free]]. exists (val (axis i) u). split.
    + apply in_map_iff. exists i. split;[reflexivity|apply in_seq;lia].
    + now rewrite free.
Qed.

Lemma origin_read u : result origin u=true <-> val [] u=0.
Proof. apply Nat.eqb_eq. Qed.

Lemma marked_read h k q f u : 0<h -> h+k<q -> DepthRows.known h k q u f ->
  (result (marked h k q f) u=true <->
   val [] u=0 /\ TripleAsk.wins (h+k) (MarkerCount.tickets h k) u).
Proof.
  intros pos gap seen.
  rewrite (@DepthRows.exchange h k (h+k) q u _ _ _ ltac:(lia) gap
    (@TriplePack.all_fit h k pos) seen).
  unfold marked,result,answer,TripleAsk.found. cbn [fst snd map hd List.tl].
  rewrite andb_true_iff,Nat.eqb_eq,existsb_exists. apply and_iff_compat_l.
  split.
  - intros [v [mem hit]]. apply in_map_iff in mem as [x [<- m]].
    exists x. split;[exact m|now apply Nat.leb_le].
  - intros [x [m hit]]. exists (val x u). split;[apply in_map_iff;now exists x|now apply Nat.leb_le].
Qed.

Lemma cheap h k q u j : vlevel_wf (width h k) u -> bcut h k<q -> j<=k ->
  val (line h k j q) u<=bcut h k -> (total h k u <-> val [] u=0).
Proof.
  intros wf cap le ok. rewrite (@classify h k u wf).
  destruct (@DepthRay.free h k j q u ltac:(lia)) as [free eq].
  split;[tauto|intro zero]. split;[exact zero|]. split.
  - apply (@route_hit h k u _ j free). lia.
  - split;[apply (@route_hit h k u _ j free);lia|right;now exists j].
Qed.

Print Assumptions bare_fit.
Print Assumptions origin_fit.
Print Assumptions marked_fit.
Print Assumptions bare_read.
Print Assumptions origin_read.
Print Assumptions marked_read.
Print Assumptions cheap.
