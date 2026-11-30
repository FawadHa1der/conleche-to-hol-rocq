(** Live's optional indexed stores use the actual shared-reference swap.
    Missing entries perform no call. An occupied or temporarily held cell
    completes without assuming all report readers are quiescent. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefSwapCall SourceTypedRefGetCall ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceLiveReferenceArray.
Definition Ref:=SourceTypedRefProtocol.State nat unit.
Definition Model:=Forall2(fun value(ref:Ref)=>SourceTypedRefProtocol.Good value ref).
Definition Ready who(refs:list Ref):=forall index ref,nth_error refs index=Some ref->SourceTypedRefGetCall.Available nat unit who ref.
Lemma size values refs:Model values refs->length values=length refs.
Proof. intro Match;induction Match;cbn[length];congruence. Qed.
Lemma selected values refs:Model values refs->forall index ref,nth_error refs index=Some ref->exists value,nth_error values index=Some value /\ SourceTypedRefProtocol.Good value ref.
Proof.
 intro Match;induction Match as[|value ref values refs Good Match IH];intros[|index]cell At;cbn[nth_error]in At;try discriminate.
 - injection At as Equal;subst cell;exists value;split;[reflexivity|exact Good].
 - destruct(IH index cell At)as[v[Value Valid]];exists v;split;assumption.
Qed.
Lemma replaced values refs:Model values refs->forall index value ref,SourceTypedRefProtocol.Good value ref->
 Model(ExportRoundsSet.set nat values index value)(ExportRoundsSet.set Ref refs index ref).
Proof.
 intro Match;induction Match as[|old cell values refs Valid Match IH];intros[|index]value ref Good;cbn[ExportRoundsSet.set].
 - constructor.
 - constructor.
 - constructor;assumption.
 - constructor;[exact Valid|apply IH;exact Good].
Qed.
Lemma outside A(xs:list A):forall index value,length xs<=index->ExportRoundsSet.set A xs index value=xs.
Proof. induction xs;intros[|index]value Bound;cbn[ExportRoundsSet.set length]in *;try reflexivity;try lia;f_equal;apply IHxs;lia. Qed.
Lemma ready_set who refs index ref:Ready who refs->SourceTypedRefGetCall.Available nat unit who ref->
 Ready who(ExportRoundsSet.set Ref refs index ref).
Proof.
 intros Before Good key cell At;rewrite ExportRoundsSet.lookup in At.
 destruct(key=?index);[destruct(index<?length refs);[injection At as Equal;subst cell;exact Good|discriminate]|eapply Before;exact At].
Qed.
Inductive Write who index value:list Ref->list Ref->Prop:=
 |missing:forall refs,nth_error refs index=None->Write who index value refs refs
 |stored:forall refs cell events out old,nth_error refs index=Some cell->SourceTypedRefSwapCall.Call nat unit who value cell events out old->
   Write who index value refs(ExportRoundsSet.set Ref refs index out).
Theorem complete who index value values refs:Model values refs->Ready who refs->exists out,
 Write who index value refs out /\ Model(ExportRoundsSet.set nat values index value)out /\ Ready who out.
Proof.
 intros Match Available;destruct(nth_error refs index)as[cell|]eqn:At.
 - destruct(selected values refs Match index cell At)as[old[Value Good]].
   destruct(SourceTypedRefSwapCall.complete nat unit who value cell old Good(Available index cell At))as(events & out & returned & Call & Bound & ReadyOut & NewGood).
   exists(ExportRoundsSet.set Ref refs index out);split;[eapply stored;[exact At|exact Call]|split;[apply replaced;assumption|apply ready_set;assumption]].
 - exists refs;split;[apply missing;exact At|split;[|exact Available]].
   apply nth_error_None in At;rewrite outside;[exact Match|rewrite(size values refs Match);exact At].
Qed.
Theorem length_preserved who index value refs out:Write who index value refs out->length out=length refs.
Proof. intro Run;destruct Run;[reflexivity|apply ExportRoundsSet.size]. Qed.
End SourceLiveReferenceArray.
Print Assumptions SourceLiveReferenceArray.complete.
