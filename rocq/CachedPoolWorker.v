(** checkWorker's finite normal-return value traces, driven by observed atomic
    claims and limit reads. A missing observation means the trace is incomplete,
    not an input rejection. Every stored success comes from the actual check. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax CachedPending CachedRecordEvidence CachedPoolOne.
Import ListNotations.
Unset Implicit Arguments.
Module CachedPoolWorker.
Definition Checked mode fe pcs(r:CachedPending.Result nat):=match r with
 |inl _=>True|inr k=>CachedRecordEvidence.GroupChecked mode fe pcs k end.
Definition Good mode fe pcs rows:=Forall(fun x:nat*CachedPending.Result nat=>Checked mode fe pcs(snd x))rows.
Fixpoint run mode fe pcs fuel(claims:list(nat*nat))(acc:list(nat*CachedPending.Result nat)):=match fuel with
 |0=>Some acc|S fuel=>match claims with
   |[]=>None|(k,limit)::rest=>match nth_error pcs k with
     |None=>Some acc|Some pc=>run mode fe pcs fuel rest(fst(CachedPoolOne.raw mode fe k pc limit acc))end end end.
Theorem record mode fe pcs k pc:nth_error pcs k=Some pc->Checked mode fe pcs(CachedPending.worker mode fe k pc).
Proof.
 intro Found;unfold CachedPending.worker;destruct(CachedPending.fresh mode fe pc)as[err|[]]eqn:Check;[exact I|].
 unfold Checked,CachedRecordEvidence.GroupChecked;rewrite Found;exact Check.
Qed.
Theorem one mode fe pcs k pc limit acc:nth_error pcs k=Some pc->Good mode fe pcs acc->
 Good mode fe pcs(fst(CachedPoolOne.raw mode fe k pc limit acc)).
Proof.
 intros Found Before;unfold CachedPoolOne.raw;destruct(k<?limit);[|exact Before].
 cbn[fst];apply Forall_app;split;[exact Before|constructor;[apply record;exact Found|constructor]].
Qed.
Theorem sound mode fe pcs fuel:forall claims acc out,Good mode fe pcs acc->run mode fe pcs fuel claims acc=Some out->Good mode fe pcs out.
Proof.
 induction fuel;intros claims acc out Good Run;cbn[run]in Run.
 - injection Run;intro;subst;exact Good.
 - destruct claims as[|[k limit]rest];[discriminate|].
   destruct(nth_error pcs k)as[pc|]eqn:Found.
   + apply IHfuel with(claims:=rest)(acc:=fst(CachedPoolOne.raw mode fe k pc limit acc));[apply one;assumption|exact Run].
   + injection Run;intro;subst;exact Good.
Qed.
Theorem initial mode fe pcs claims out:run mode fe pcs(S(length pcs))claims[]=Some out->Good mode fe pcs out.
Proof. apply sound;constructor. Qed.
End CachedPoolWorker.
Print Assumptions CachedPoolWorker.initial.
