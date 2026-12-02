(** Immutable origins of the tasks created at ParInstall.lean 993--996.
    The handle is an abstract task identity, not a worker lane or a native
    thread identifier. This ledger contains no task result or completion rule.
    The source noMark choice is retained in the shared-object descriptor. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceStats.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelInstallTaskOrigins.
Inductive Priority:=Dedicated.
Record Body:=body{shared:nat;noMark:bool;lane:nat;timing:SourceStats.WStats;
 continuation:option nat;low:nat;high:nat}.
Definition worker sharedId marking laneId:=
 body sharedId marking laneId SourceStats.empty None 0 0.
Record Origin:=origin{handle:nat;priority:Priority;code:Body}.
Definition Ledger:=list Origin.
Definition handles(ledger:Ledger):=map handle ledger.
Definition Fresh h ledger:=~In h(handles ledger).
Definition allocate ledger h sharedId marking laneId:=
 ledger++[origin h Dedicated(worker sharedId marking laneId)].
Fixpoint ordered sharedId marking first(tasks:list nat):Ledger:=match tasks with
 |[]=>[]|h::rest=>origin h Dedicated(worker sharedId marking first)::
   ordered sharedId marking(S first)rest end.
Lemma ordered_handles sharedId marking first tasks:
 handles(ordered sharedId marking first tasks)=tasks.
Proof.
 revert first;induction tasks as[|h rest IH];intro first.
 - reflexivity.
 - change(h::handles(ordered sharedId marking(S first)rest)=h::rest).
   f_equal;apply IH.
Qed.
Lemma ordered_snoc sharedId marking first tasks h:
 ordered sharedId marking first(tasks++[h])=
 ordered sharedId marking first tasks++[origin h Dedicated(worker sharedId marking(first+length tasks))].
Proof.
 revert first;induction tasks as[|a rest IH];intro first;cbn[ordered app length].
 - rewrite Nat.add_0_r;reflexivity.
 - rewrite IH;replace(S first+length rest)with(first+S(length rest))by lia;reflexivity.
Qed.
Lemma ordered_nth sharedId marking first tasks index h:
 nth_error tasks index=Some h->
 nth_error(ordered sharedId marking first tasks)index=
 Some(origin h Dedicated(worker sharedId marking(first+index))).
Proof.
 revert first index;induction tasks as[|a rest IH];intros first index At;destruct index;cbn[nth_error ordered]in *;try discriminate.
 - injection At as Same;subst a;rewrite Nat.add_0_r;reflexivity.
 - rewrite(IH(S first)index At);replace(S first+index)with(first+S index)by lia;reflexivity.
Qed.
Lemma snoc_nodup A(xs:list A)x:NoDup xs->~In x xs->NoDup(xs++[x]).
Proof.
 intros Good;induction Good as[|a rest Outside Good IH];intro Freshness;cbn[app].
 - constructor;[intro Bad;inversion Bad|constructor].
 - constructor.
   + intro Member;apply in_app_or in Member as[Member|Member];[contradiction|].
     cbn[In]in Member;destruct Member as[Same|Bad];[subst a;apply Freshness;left;reflexivity|contradiction].
   + apply IH;intro Bad;apply Freshness;right;exact Bad.
Qed.
Lemma appended_unique A(first last:list A):NoDup(first++last)->
 NoDup last /\ forall x,In x first->~In x last.
Proof.
 induction first as[|a rest IH];cbn[app];intro Unique.
 - split;[exact Unique|intros x Bad;inversion Bad].
 - inversion Unique as[|head tail Outside Tail];subst.
   destruct(IH Tail)as[Last Disjoint];split;[exact Last|].
   intros x[Same|Earlier]Later.
   + subst x;apply Outside;apply in_or_app;right;exact Later.
   + exact(Disjoint x Earlier Later).
Qed.
Theorem allocation_fresh ledger h sharedId marking laneId:
 NoDup(handles ledger)->Fresh h ledger->
 NoDup(handles(allocate ledger h sharedId marking laneId)).
Proof. intros Good Free;unfold handles,allocate;rewrite map_app;cbn[map];apply snoc_nodup;assumption. Qed.
Theorem allocation_retains ledger h sharedId marking laneId old:
 In old ledger->In old(allocate ledger h sharedId marking laneId).
Proof. intro Member;apply in_or_app;left;exact Member. Qed.
Theorem ordered_lane sharedId marking tasks index h:
 nth_error tasks index=Some h->
 nth_error(ordered sharedId marking 0 tasks)index=
 Some(origin h Dedicated(worker sharedId marking index)).
Proof. intro At;exact(ordered_nth sharedId marking 0 tasks index h At). Qed.
End SourceParallelInstallTaskOrigins.
Print Assumptions SourceParallelInstallTaskOrigins.allocation_fresh.
Print Assumptions SourceParallelInstallTaskOrigins.ordered_lane.
