(** The base builder's insertIfNew and shardInsert value semantics. Entries
    retain the first occurrence of a name, including duplicate predictions. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceDeferredBase.
Import ListNotations SourceDeferredBase.
Unset Implicit Arguments.
Module SourceBaseInsert.
Definition PredictedSlots:=list(Name*(nat*nat)).
Definition SlotsOf(slots:PredictedSlots)(m:list(Name*Entry)):=
 forall n c x,get m n=Some(c,x)->exists s,nth_error slots c=Some s /\ fst s=n.
Definition insertIfNew n v m:=match get m n with
 |None=>(n,v)::m|Some _=>m end.
Definition step(slots:PredictedSlots)off m i:=match nth_error slots(off+i)with
 |None=>m|Some(n,x)=>insertIfNew n(off+i,x)m end.
Definition shardInsert slots off cs m:=fold_left(step slots off)cs m.
Theorem get_insert n v m q:get(insertIfNew n v m)q=
 if Name_eqb n q then match get m n with None=>Some v|Some w=>Some w end else get m q.
Proof.
 unfold insertIfNew;destruct(get m n)as[w|]eqn:Found.
 - destruct(Name_eqb n q)eqn:Same;[apply Name_eqb_eq in Same;subst q;exact Found|reflexivity].
 - reflexivity.
Qed.
Theorem empty slots:SlotsOf slots [].
Proof. intros n c x Found;discriminate. Qed.
Theorem step_slots slots off m i:SlotsOf slots m->SlotsOf slots(step slots off m i).
Proof.
 intro Before;unfold step;destruct(nth_error slots(off+i))as[[key y]|]eqn:Slot;[|exact Before].
 intros n c x Found;rewrite get_insert in Found;destruct(Name_eqb key n)eqn:Same.
 - apply Name_eqb_eq in Same;subst n;destruct(get m key)as[w|]eqn:Old.
   + apply(Before key c x);rewrite Old;exact Found.
   + injection Found;intros;subst;eexists;split;[exact Slot|reflexivity].
 - exact(Before n c x Found).
Qed.
Theorem shard_slots slots off cs:forall m,SlotsOf slots m->SlotsOf slots(shardInsert slots off cs m).
Proof.
 unfold shardInsert;induction cs as[|i cs IH];intros m Before;[exact Before|].
 cbn[fold_left];apply IH,step_slots;exact Before.
Qed.
End SourceBaseInsert.
Print Assumptions SourceBaseInsert.get_insert.
Print Assumptions SourceBaseInsert.shard_slots.
