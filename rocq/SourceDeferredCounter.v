(** A checked predicted slot changes exactly its own name when the base's
    visibility advances, including its record's last projection table. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax SourceDeferredBase SourceDeferredSlots.
Import ListNotations SourceDeferredBase.
Unset Implicit Arguments.
Module SourceDeferredCounter.
Lemma other_counter hash B n m v c x y:BaseInj hash B->baseGet hash B n=Some(c,x)->baseGet hash B m=Some(v,y)->
 n<>m->c<>v.
Proof. intros Inj Left Right Different Same;subst c;apply Different;eapply Inj;eassumption. Qed.
Lemma next_gate c v:c<>v->(c<?S v)=(c<?v).
Proof. intro Different;destruct(c<?S v)eqn:Next;destruct(c<?v)eqn:Old;try reflexivity;
 apply Nat.ltb_lt in Next||apply Nat.ltb_ge in Next;apply Nat.ltb_lt in Old||apply Nat.ltb_ge in Old;lia. Qed.
Theorem find_step hash B slots v ci Q:BaseInj hash B->SourceDeferredSlots.slotOk hash B slots Q v ci=true->forall n,
 find hash B slots(S v)n=if Name_eqb(ci_name ci)n then Some ci else find hash B slots v n.
Proof.
 intros Inj Checked n;destruct(SourceDeferredSlots.slot_ok hash B slots Q v ci Checked)as[k[j[Base[Slot Tables]]]].
 destruct(Name_eqb(ci_name ci)n)eqn:Same.
 - apply Name_eqb_eq in Same;subst n;unfold find;rewrite Base.
   assert(Inside:(v<?S v)=true)by(apply Nat.ltb_lt;lia);rewrite Inside;exact Slot.
 - apply Name_eqb_neq in Same;unfold find;destruct(baseGet hash B n)as[[c[x y]]|]eqn:Other;[|reflexivity].
   rewrite next_gate;[reflexivity|eapply other_counter;[exact Inj|exact Other|exact Base|congruence]].
Qed.
Theorem table_step hash B slots v ci Q:BaseInj hash B->SourceDeferredSlots.slotOk hash B slots Q v ci=true->forall n,
 findTable hash B slots(S v)n=if Name_eqb(ci_name ci)n then lastTable n Q else findTable hash B slots v n.
Proof.
 intros Inj Checked n;destruct(SourceDeferredSlots.slot_ok hash B slots Q v ci Checked)as[k[j[Base[Slot Tables]]]].
 destruct(Name_eqb(ci_name ci)n)eqn:Same.
 - apply Name_eqb_eq in Same;subst n;unfold findTable;rewrite Base.
   assert(Inside:(v<?S v)=true)by(apply Nat.ltb_lt;lia);rewrite Inside,Tables;reflexivity.
 - apply Name_eqb_neq in Same;unfold findTable;destruct(baseGet hash B n)as[[c[x y]]|]eqn:Other;[|reflexivity].
   rewrite next_gate;[reflexivity|eapply other_counter;[exact Inj|exact Other|exact Base|congruence]].
Qed.
End SourceDeferredCounter.
Print Assumptions SourceDeferredCounter.find_step.
Print Assumptions SourceDeferredCounter.table_step.
