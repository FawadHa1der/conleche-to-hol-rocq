(** Every actual worker result index is within the pending array. Consequently
    every source mergeResults set! is in bounds, throughout the merge. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax CachedPending CachedPoolOne CachedPoolWorker CachedPoolResults CachedPoolExecution ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module CachedPoolBounds.
Definition Bounded n rows:=Forall(fun x:nat*CachedPending.Result nat=>fst x<n)rows.
Lemma one mode fe pcs k pc limit acc:nth_error pcs k=Some pc->Bounded(length pcs)acc->
 Bounded(length pcs)(fst(CachedPoolOne.raw mode fe k pc limit acc)).
Proof.
 intros Found Before;unfold CachedPoolOne.raw;destruct(k<?limit);[|exact Before].
 cbn[fst];apply Forall_app;split;[exact Before|constructor;[|constructor]].
 cbn[fst];apply nth_error_Some;rewrite Found;discriminate.
Qed.
Theorem worker mode fe pcs fuel:forall claims acc out,Bounded(length pcs)acc->
 CachedPoolWorker.run mode fe pcs fuel claims acc=Some out->Bounded(length pcs)out.
Proof.
 induction fuel;intros claims acc out Before Run;cbn[CachedPoolWorker.run]in Run.
 - injection Run;intro;subst;exact Before.
 - destruct claims as[|[k limit]rest];[discriminate|].
   destruct(nth_error pcs k)as[pc|]eqn:Found.
   + apply IHfuel with(claims:=rest)(acc:=fst(CachedPoolOne.raw mode fe k pc limit acc));[apply one;assumption|exact Run].
   + injection Run;intro;subst;exact Before.
Qed.
Theorem gather mode fe pcs streams:forall acc groups,Forall(Bounded(length pcs))acc->
 CachedPoolExecution.gather mode fe pcs streams acc=Some groups->Forall(Bounded(length pcs))groups.
Proof.
 induction streams as[|claims streams IH];intros acc groups Before Run;cbn[CachedPoolExecution.gather]in Run.
 - injection Run;intro;subst;exact Before.
 - destruct(CachedPoolWorker.run mode fe pcs(S(length pcs))claims[])as[rows|]eqn:Worker;[|discriminate].
   apply IH with(acc:=rows::acc);[constructor;[eapply worker;[constructor|exact Worker]|exact Before]|exact Run].
Qed.
Inductive SafeRows:list(option(CachedPending.Result nat))->list(nat*CachedPending.Result nat)->Prop:=
 |rows_nil:forall tab,SafeRows tab[]
 |rows_cons:forall tab k r rest,k<length tab->SafeRows(CachedPoolResults.put(CachedPending.Result nat)tab(k,r))rest->SafeRows tab((k,r)::rest).
Inductive SafeMerge:list(option(CachedPending.Result nat))->list(list(nat*CachedPending.Result nat))->Prop:=
 |merge_nil:forall tab,SafeMerge tab[]
 |merge_cons:forall tab rs rest,SafeRows tab rs->SafeMerge(fold_left(CachedPoolResults.put(CachedPending.Result nat))rs tab)rest->SafeMerge tab(rs::rest).
Lemma rows n rs:Bounded n rs->forall tab,length tab=n->SafeRows tab rs.
Proof.
 intro Bounds;induction Bounds as[|[k r]rs Bound Rest IH];intros tab Size;[constructor|].
 constructor;[rewrite Size;exact Bound|apply IH;unfold CachedPoolResults.put;rewrite ExportRoundsSet.size;exact Size].
Qed.
Lemma merge n groups:Forall(Bounded n)groups->forall tab,length tab=n->SafeMerge tab groups.
Proof.
 intro Bounds;induction Bounds;intros tab Size;[constructor|].
 constructor;[apply rows with(n:=n);assumption|apply IHBounds;rewrite CachedPoolResults.rows_size;exact Size].
Qed.
Theorem executed mode fe pcs streams groups:CachedPoolExecution.gather mode fe pcs streams[]=Some groups->
 SafeMerge(repeat None(length pcs))groups.
Proof.
 intro Run;apply merge with(n:=length pcs);[eapply gather;[constructor|exact Run]|apply repeat_length].
Qed.
End CachedPoolBounds.
Print Assumptions CachedPoolBounds.executed.
