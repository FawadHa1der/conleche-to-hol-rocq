(** Literal nextReady control, including the short-circuit stop test,
    retained pop/count replies, exact 64-record cursor claim, and the
    condition wait's release/wake/reacquire sequence. Events are call
    results; separate refinements must supply them from the actual shared
    references and mutex. No condition assumes lo <= hi after saturation. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceSchedulerCursorCalls.
Unset Implicit Arguments.
Module SourceSchedulerNextReadyControl.
Inductive Phase:=Stop|Pop|Cursor|Claim|Count(key:nat)|Request|Acquiring
 |LockedStop|LockedCount|Wait|Sleeping|Reacquiring|Unlock|Returned(answer:option nat).
Record State:=mkState{lo:nat;hi:nat;phase:Phase}.
Inductive Event:=ReadStop(value:bool)|Popped(answer:option nat)|SelectLocal|StartClaim|Claimed(old:nat)
 |Decremented(ready:bool)|Requested|Acquired|ReadCount(value:nat)|Waited|Woken|Unlocked.
Definition next s p:=mkState(lo s)(hi s)p.
Definition selected n key low high:=mkState low high(if key<?n then Count key else Request).
Definition advance n s event:option State:=match phase s,event with
 |Stop,ReadStop stopped=>Some(next s(if stopped then Returned None else Pop))
 |Pop,Popped(Some key)=>Some(next s(Returned(Some key)))
 |Pop,Popped None=>Some(next s Cursor)
 |Cursor,SelectLocal=>if lo s<?hi s then Some(selected n(lo s)(S(lo s))(hi s))else None
 |Cursor,StartClaim=>if lo s<?hi s then None else Some(next s Claim)
 |Claim,Claimed old=>Some(selected n old(S old)(SourceSchedulerCursorCalls.next n old))
 |Count key,Decremented ready=>Some(next s(if ready then Returned(Some key)else Stop))
 |Request,Requested=>Some(next s Acquiring)
 |Acquiring,Acquired=>Some(next s LockedStop)
 |LockedStop,ReadStop stopped=>Some(next s(if stopped then Unlock else LockedCount))
 |LockedCount,ReadCount value=>Some(next s(if value=?0 then Wait else Unlock))
 |Wait,Waited=>Some(next s Sleeping)
 |Sleeping,Woken=>Some(next s Reacquiring)
 |Reacquiring,Acquired=>Some(next s Unlock)
 |Unlock,Unlocked=>Some(next s Stop)
 |_,_=>None end.
Definition Bounded n s:=match phase s with Count key=>key<n|_=>True end.
Lemma selected_bound n key low high:Bounded n(selected n key low high).
Proof. unfold selected,Bounded;cbn[phase];destruct(key<?n)eqn:Inside;[apply Nat.ltb_lt;exact Inside|exact I]. Qed.
Theorem bound n s event out:advance n s event=Some out->Bounded n out.
Proof.
 unfold advance;destruct(phase s);destruct event;
 repeat match goal with
 | |- context[if ?test then _ else _]=>destruct test
 | |- context[match ?answer with Some _=>_ |None=>_ end]=>destruct answer
 end;try discriminate;intro Run;injection Run as Equal;subst out;try exact I;apply selected_bound.
Qed.
Theorem terminal n low high answer event:advance n(mkState low high(Returned answer))event=None.
Proof. destruct event;reflexivity. Qed.
Theorem stopped n low high:advance n(mkState low high Stop)(ReadStop true)=Some(mkState low high(Returned None)).
Proof. reflexivity. Qed.
Theorem locked_stopped n low high:advance n(mkState low high LockedStop)(ReadStop true)=Some(mkState low high Unlock).
Proof. reflexivity. Qed.
Theorem count_guard n low high value:advance n(mkState low high LockedCount)(ReadCount value)=Some(mkState low high Wait)<->value=0.
Proof.
 cbn[advance phase next lo hi];destruct(value=?0)eqn:Zero.
 - split;[intro;apply Nat.eqb_eq;exact Zero|intro;reflexivity].
 - split;[discriminate|intro Equal;subst value;discriminate].
Qed.
Theorem local n low high:low<high->advance n(mkState low high Cursor)SelectLocal=Some(selected n low(S low)high).
Proof. intro Inside;cbn[advance phase lo hi];apply Nat.ltb_lt in Inside;rewrite Inside;reflexivity. Qed.
Theorem fresh n low high old:advance n(mkState low high Claim)(Claimed old)=Some(selected n old(S old)(SourceSchedulerCursorCalls.next n old)).
Proof. reflexivity. Qed.
Theorem saturated n low high:advance n(mkState low high Claim)(Claimed n)=Some(mkState(S n)n Request).
Proof. cbn[advance phase];rewrite SourceSchedulerCursorCalls.saturated;unfold selected;rewrite Nat.ltb_irrefl;reflexivity. Qed.
Theorem no_count_when_stopped n low high out:advance n(mkState low high LockedStop)(ReadStop true)=Some out->phase out=Unlock.
Proof. intro Run;injection Run as Equal;subst out;reflexivity. Qed.
End SourceSchedulerNextReadyControl.
Print Assumptions SourceSchedulerNextReadyControl.bound.
Print Assumptions SourceSchedulerNextReadyControl.saturated.
