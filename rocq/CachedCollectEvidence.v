(** Actual ordered collection recovers every pending check from source-style
    proof-carrying replies, without assuming a complete/correct worker schedule. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax CachedPending CachedRecordEvidence.
Import ListNotations CachedRecordEvidence.
Unset Implicit Arguments.
Module CachedCollectEvidence.
Definition eraseTable mode fe pcs(tab:list(option(Result mode fe pcs))):=map(option_map(erase mode fe pcs))tab.
Lemma collect_checked mode fe pcs rest:forall j tab,
 (forall i pc,nth_error rest i=Some pc->nth_error pcs(j+i)=Some pc)->
 CachedPending.collect rest(eraseTable mode fe pcs tab)j=inr tt->
 Forall(fun pc=>CachedPending.fresh mode fe pc=inr tt)rest.
Proof.
 induction rest as[|pc rest IH];intros j tab Positions Collected;[constructor|].
 destruct tab as[|[[err|[k Checked]]|]tab];try discriminate.
 change((if k=?j then CachedPending.collect rest(eraseTable mode fe pcs tab)(S j)
   else inl(CachedPending.WrongRecord(CachedPending.position pc)j k))=inr tt)in Collected.
 destruct(k=?j)eqn:Index;[|discriminate];apply Nat.eqb_eq in Index;subst k.
 constructor.
 - unfold GroupChecked in Checked;pose proof(Positions 0 pc eq_refl)as Found;rewrite Nat.add_0_r in Found;rewrite Found in Checked;exact Checked.
 - apply IH with(j:=S j)(tab:=tab);[|exact Collected].
   intros i p Found;replace(S j+i)with(j+S i)by lia;exact(Positions(S i)p Found).
Qed.
Theorem accepted mode fe pcs tab:CachedPending.collect pcs(eraseTable mode fe pcs tab)0=inr tt->
 CachedPending.walk mode fe pcs=inr tt.
Proof.
 intro Accepted;apply CachedPending.walk_success.
 pose proof(collect_checked mode fe pcs pcs 0 tab(fun _ _ H=>H)Accepted)as All.
 apply Forall_forall;intros pc Member;apply CachedPending.fresh_success.
 apply Forall_forall with(x:=pc)in All;assumption.
Qed.
End CachedCollectEvidence.
Print Assumptions CachedCollectEvidence.accepted.
