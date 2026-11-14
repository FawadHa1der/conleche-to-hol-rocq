(** checkOne's actual result/limit values and erased result array. Performance
    counters and runtime ordering are not part of this value projection. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax CachedPending CachedRecordEvidence.
Import ListNotations CachedRecordEvidence.
Unset Implicit Arguments.
Module CachedPoolOne.
Definition bad A(r:CachedPending.Result A):=match r with inl _=>true|inr _=>false end.
Definition lowered k limit r:=if bad nat r then Nat.min limit k else limit.
Definition run mode fe pcs k pc Found limit(acc:list(nat*Result mode fe pcs)):=
 if k<?limit then let r:=worker mode fe pcs k pc Found in
 (acc++[(k,r)],lowered k limit(erase mode fe pcs r))else(acc,limit).
Definition raw mode fe k pc limit(acc:list(nat*CachedPending.Result nat)):=
 if k<?limit then let r:=CachedPending.worker mode fe k pc in(acc++[(k,r)],lowered k limit r)else(acc,limit).
Definition eraseRows mode fe pcs:=map(fun x:nat*Result mode fe pcs=>(fst x,erase mode fe pcs(snd x))).
Theorem value mode fe pcs k pc Found limit acc:
 (eraseRows mode fe pcs(fst(run mode fe pcs k pc Found limit acc)),snd(run mode fe pcs k pc Found limit acc))=
 raw mode fe k pc limit(eraseRows mode fe pcs acc).
Proof.
 unfold run,raw;destruct(k<?limit);[|reflexivity].
 cbn[fst snd];unfold eraseRows;rewrite map_app;cbn[map fst snd];rewrite worker_value;reflexivity.
Qed.
Theorem limit_decreases mode fe pcs k pc Found limit acc:snd(run mode fe pcs k pc Found limit acc)<=limit.
Proof.
 unfold run;destruct(k<?limit);cbn[snd];[unfold lowered;destruct(bad nat _);[apply Nat.le_min_l|]|];reflexivity.
Qed.
End CachedPoolOne.
Print Assumptions CachedPoolOne.value.
Print Assumptions CachedPoolOne.limit_decreases.
