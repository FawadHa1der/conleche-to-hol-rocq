From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData PickTable.
From Joint Require PickRead AppendPickCore AppendPickBatch.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
From Stdlib Require Import Permutation.
From Joint Require Import SliceNames SliceRaw SliceDemand SlicePrune.
From Joint Require PickBatch AutoPrior AutoPriorFuel.

(** A bounded sweep followed by one backwards dependency scan.
    Unlike the reference search this computes no permutations. *)
Definition run f env rs :=
  match PickBatch.hint rs with
  | None=>None
  | Some a=>
    let ns:=prior a env rs in
    match AppendPickBatch.run f ns a env rs with
    | None=>None
    | Some out=>Some (ns,a,out)
    end
  end.

Lemma selected f env rs ns a out : run f env rs=Some (ns,a,out) <->
  PickBatch.hint rs=Some a /\ ns=prior a env rs /\
  AppendPickBatch.run f ns a env rs=Some out.
Proof.
  unfold run. split.
  - destruct (PickBatch.hint rs) as [b|];[|discriminate].
    destruct (AppendPickBatch.run _ _ _ _ _) as [result|] eqn:found;[|discriminate].
    intro e. injection e as <- <- <-. auto.
  - intros (-> & -> & ok). now rewrite ok.
Qed.

Theorem exact f env rs out :
  (exists ns a,run f env rs=Some (ns,a,out)) <->
  (exists p b,AppendPickBatch.grammar p b env rs) /\ check_declarations f env rs=Accept out.
Proof.
  split.
  - intros (ns & a & hit). apply selected in hit as [_ [_ accept]].
    apply AppendPickBatch.public in accept as [form yes]. split;[now exists ns,a|assumption].
  - intros [(p & b & form) checked].
    destruct (AutoPrior.choose form) as (a & names & hint & same & _).
    exists (prior a env rs),a. apply selected. split;[assumption|]. split;[reflexivity|].
    apply AppendPickBatch.public. split;[exact (proj1 (extract same))|assumption].
Qed.

Theorem necessary f env rs ns a out : run f env rs=Some (ns,a,out) ->
  NoDup ns /\ closed env ns /\ least env (needed rs) ns.
Proof.
  rewrite selected. intros (_ & -> & found).
  apply AppendPickBatch.public in found as [form _].
  pose proof (proj1 (raw _ _ _ _) form) as [read _].
  split;[exact (unique read)|]. split;[exact (closure read)|exact (proj2 (extract form))].
Qed.

Theorem least_names f env rs ns a out : run f env rs=Some (ns,a,out) ->
  forall other b,AppendPickBatch.grammar other b env rs -> incl ns other.
Proof.
  intros hit other b form.
  destruct (necessary hit) as (_ & _ & _ & min). apply min.
  - exact (closure (proj1 (proj1 (raw _ _ _ _) form))).
  - exact (needs form).
Qed.

Theorem reference f env rs ns a out : run f env rs=Some (ns,a,out) ->
  exists order,AutoPrior.auto f env rs=Some (order,a,out) /\ Permutation ns order.
Proof.
  intro found.
  destruct (proj2 (AutoPrior.exact f env rs out)
    (proj1 (exact f env rs out) (ex_intro _ ns (ex_intro _ a found)))) as (other & b & ok).
  pose proof (AutoPrior.sound ok) as x. apply AppendPickBatch.public in x as [form _].
  pose proof (proj1 (AutoPrior.selected f env rs other b out) ok) as [hint _].
  pose proof found as parsed. apply selected in parsed as [eq [_ y]].
  rewrite eq in hint. injection hint as <-. exists other. split;[assumption|].
  apply AppendPickBatch.public in y as [original _].
  pose proof (proj1 (necessary found)) as nd.
  pose proof (@least_names f env rs ns a out found other a form) as sub.
  apply NoDup_Permutation;[exact nd|exact (proj1 (AutoPrior.coverage form))|].
  intros n. split;[now apply sub|].
  exact ((NoDup_length_incl nd (@AutoPrior.minimal f env rs other a out ok ns a original) sub) n).
Qed.

Theorem fuels f env rs ns a out : run f env rs=Some (ns,a,out) ->
  exists p,p<=f /\ (p=0 <-> rs=[]) /\ AutoPriorFuel.profile env rs out p /\
    forall g,run g env rs=if p<=?g then Some (ns,a,out) else None.
Proof.
  intro found. destruct (reference found) as (order & win & _).
  destruct (AutoPriorFuel.all_fuels win) as (p & fits & zero & profile & _).
  exists p. split;[assumption|]. split;[assumption|]. split;[assumption|].
  intro g. destruct (Nat.leb_spec p g) as [ok|small].
  - apply selected in found as (hint & eq & old). apply selected. split;[exact hint|].
    split;[assumption|]. apply AppendPickBatch.public. apply AppendPickBatch.public in old.
    split;[tauto|apply profile;auto].
  - destruct (run g env rs) as [[[names b] result]|] eqn:test;[|reflexivity].
    apply selected in test as [_ [_ hit]]. apply AppendPickBatch.public in hit as [_ yes].
    apply profile in yes. lia.
Qed.

Print Assumptions selected.
Print Assumptions exact.
Print Assumptions necessary.
Print Assumptions least_names.
Print Assumptions reference.
Print Assumptions fuels.
