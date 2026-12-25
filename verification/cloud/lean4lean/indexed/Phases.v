(** Batches have a worst-case total length. Later lists see only
    replies from earlier rounds. Even infeasible replies must result
    in bounded lists. Empty batches allow early termination. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel WindowCount WinnerHeight.
From Joint Require PeakStatic PeakMachine.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation answer := PeakStatic.answer.
Local Abbreviation total := PeakMachine.total.

Definition two h k D n H :=
  exists (first:list (list nat)) (next:list nat->list (list nat))
         (read:list nat->list nat->bool),
  bounded H first /\
  (forall rs,length first+length (next rs)<=n /\ bounded H (next rs)) /\
  forall u,vlevel_wf (width h k) u -> depth u<=D ->
    let rs:=answer first u in
    (read rs (answer (next rs) u)=true <-> total h k u).

Definition three h k D n H :=
  exists (first:list (list nat)) (next:list nat->list (list nat))
         (last:list nat->list nat->list (list nat))
         (read:list nat->list nat->list nat->bool),
  bounded H first /\ (forall rs,bounded H (next rs)) /\
  (forall rs ss,length first+length (next rs)+length (last rs ss)<=n /\
    bounded H (last rs ss)) /\
  forall u,vlevel_wf (width h k) u -> depth u<=D ->
    let rs:=answer first u in let ss:=answer (next rs) u in
    (read rs ss (answer (last rs ss) u)=true <-> total h k u).

Lemma embed h k D n H : two h k D n H -> three h k D n H.
Proof.
  intros (xs & ys & f & sm & rest & ok).
  exists xs,ys,(fun _ _=>[]),(fun rs ss _=>f rs ss).
  split;[exact sm|]. split;[intro rs;apply rest|]. split;[|exact ok].
  intros rs ss. split;[rewrite Nat.add_0_r;apply rest|constructor].
Qed.

Print Assumptions embed.
