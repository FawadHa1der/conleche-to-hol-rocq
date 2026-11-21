(** Release-loop frames are created by publication and keep their actual
    array index across calls. Dormant ghost frames contain exactly the
    initial frame that source release creates at its first invocation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceSchedulerReleaseTraversal SourceSchedulerReleaseLedger
 SourceSchedulerIssueLedger ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceReleaseFrameLifecycle.
Record Slot:=mkSlot{frame:SourceSchedulerReleaseTraversal.Frame;active:bool}.
Definition initial rows:=map(fun row=>mkSlot(SourceSchedulerReleaseTraversal.initial row)false)rows.
Definition mirror slots:=map frame slots.
Definition activate rows key slots:=match nth_error rows key,nth_error slots key with
 |Some row,Some _=>Some(ExportRoundsSet.set Slot slots key(mkSlot(SourceSchedulerReleaseTraversal.initial row)true))|_,_=>None end.
Definition issue parent slots:=match nth_error slots parent with
 |Some slot=>if active slot then
   match nth_error(SourceSchedulerReleaseTraversal.dependencies(frame slot))(SourceSchedulerReleaseTraversal.position(frame slot))with
   |Some key=>Some(ExportRoundsSet.set Slot slots parent(mkSlot
      (SourceSchedulerReleaseTraversal.mkFrame(SourceSchedulerReleaseTraversal.dependencies(frame slot))(S(SourceSchedulerReleaseTraversal.position(frame slot)))(SourceSchedulerReleaseTraversal.newly(frame slot)))true),key)
   |None=>None end else None
 |None=>None end.
Definition Valid rows started slots:=
 Forall2(fun row slot=>SourceSchedulerReleaseTraversal.dependencies(frame slot)=row /\ (active slot=false->frame slot=SourceSchedulerReleaseTraversal.initial row))rows slots /\
 forall key slot,nth_error slots key=Some slot->(active slot=true<->In key started).
Lemma mapped_set(X Y:Type)(f:X->Y)xs:forall key value,
 map f(ExportRoundsSet.set X xs key value)=ExportRoundsSet.set Y(map f xs)key(f value).
Proof. induction xs;intros[|key]value;cbn[ExportRoundsSet.set map];try reflexivity;f_equal;apply IHxs. Qed.
Lemma set_same(X:Type)(xs:list X):forall key value,nth_error xs key=Some value->ExportRoundsSet.set X xs key value=xs.
Proof.
 induction xs as[|head rest IH];intros[|key]value At;try discriminate.
 - cbn[nth_error]in At;injection At as Equal;subst value;reflexivity.
 - cbn[ExportRoundsSet.set];f_equal;apply IH;exact At.
Qed.
Lemma lookup slots key slot:nth_error slots key=Some slot->nth_error(mirror slots)key=Some(frame slot).
Proof. intro At;unfold mirror;rewrite nth_error_map,At;reflexivity. Qed.
Lemma related_lookup(X Y:Type)(rel:X->Y->Prop)rows slots:Forall2 rel rows slots->
 forall key row slot,nth_error rows key=Some row->nth_error slots key=Some slot->rel row slot.
Proof.
 intro Related;induction Related as[|r old rs rest Pair Related IH];intros[|key]row slot Row At;try discriminate.
 - cbn[nth_error]in Row,At;injection Row as Equal;injection At as Same;subst row slot;exact Pair.
 - eapply IH;eassumption.
Qed.
Theorem initial_mirror rows:mirror(initial rows)=SourceSchedulerReleaseLedger.initial rows.
Proof. unfold mirror,initial,SourceSchedulerReleaseLedger.initial;rewrite map_map;reflexivity. Qed.
Theorem initialized rows:Valid rows[](initial rows).
Proof.
 split.
 - induction rows;cbn[initial map];constructor;[split;reflexivity|exact IHrows].
 - intros key slot At;assert(In slot(initial rows))by(eapply nth_error_In;exact At).
   apply in_map_iff in H;destruct H as[row[Equal Member]];subst slot;cbn[active];split;[discriminate|contradiction].
Qed.
Theorem activation_projection rows started slots key out:Valid rows started slots->~In key started->
 activate rows key slots=Some out->mirror out=mirror slots.
Proof.
 intros[Rows Active]Fresh Run;unfold activate in Run.
 destruct(nth_error rows key)as[row|]eqn:Row;destruct(nth_error slots key)as[slot|]eqn:At;try discriminate.
 injection Run as Out;subst out.
 assert(Inactive:active slot=false).
 {destruct(active slot)eqn:Value;[exfalso;apply Fresh;apply(proj1(Active key slot At));exact Value|reflexivity]. }
 assert(Same:frame slot=SourceSchedulerReleaseTraversal.initial row).
 {exact(proj2(related_lookup _ _ _ _ _ Rows key row slot Row At)Inactive). }
 unfold mirror;rewrite mapped_set;cbn[frame];rewrite<-Same;apply set_same;apply lookup;exact At.
Qed.
Theorem issue_projection parent slots out key:issue parent slots=Some(out,key)->
 SourceSchedulerIssueLedger.issue parent(mirror slots)=Some(mirror out,key).
Proof.
 unfold issue;destruct(nth_error slots parent)as[slot|]eqn:At;[|discriminate].
 destruct(active slot);[|discriminate].
 destruct(nth_error(SourceSchedulerReleaseTraversal.dependencies(frame slot))(SourceSchedulerReleaseTraversal.position(frame slot)))as[value|]eqn:Read;[|discriminate].
 intro Run;injection Run as Out Key;subst out value;unfold SourceSchedulerIssueLedger.issue;rewrite(lookup slots parent slot At),Read.
 unfold mirror;rewrite mapped_set;reflexivity.
Qed.
End SourceReleaseFrameLifecycle.
Print Assumptions SourceReleaseFrameLifecycle.activation_projection.
Print Assumptions SourceReleaseFrameLifecycle.issue_projection.
