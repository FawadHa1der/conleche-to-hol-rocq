(** Physical references may repeat or use a different traversal order;
    their membership determines the same resolved dependency edges. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax SourceHoistIndex SourceUsedConstants SourceHoistNoteKnowledge.
Import ListNotations.
Unset Implicit Arguments.
Module SourceHoistNoteEdges.
Theorem referenced lookup names position:
 In position(SourceHoistIndex.referenced lookup names)<->
 exists name,In name names/\SourceHoistIndex.get lookup name=Some position.
Proof.
 induction names as[|name names IH];cbn[SourceHoistIndex.referenced].
 - split;[contradiction|intros[key[Empty Found]];contradiction].
 - destruct(SourceHoistIndex.get lookup name)as[chosen|]eqn:Found.
   + cbn[In];rewrite IH;split.
     * intros[Same|[key[Member Lookup]]].
       -- subst position;exists name;split;[left;reflexivity|exact Found].
       -- exists key;split;[right;exact Member|exact Lookup].
     * intros[key[[Same|Member]Lookup]].
       -- subst key;rewrite Found in Lookup;inversion Lookup;left;reflexivity.
       -- right;exists key;split;assumption.
   + rewrite IH;split.
     * intros[key[Member Lookup]];exists key;split;[right;exact Member|exact Lookup].
     * intros[key[[Same|Member]Lookup]].
       -- subst key;rewrite Found in Lookup;discriminate.
       -- exists key;split;assumption.
Qed.
Theorem introduced_same lookup index current first second:
 (forall name,In name first<->In name second)->forall position,
 SourceHoistNoteKnowledge.Introduced lookup index current first position<->
 SourceHoistNoteKnowledge.Introduced lookup index current second position.
Proof.
 intros Same position;split;intros[name[Member Pick]];exists name;split;[apply Same;exact Member|exact Pick|apply Same;exact Member|exact Pick].
Qed.
Definition resolved lookup index current names:=
 filter(fun position=>(index<?position)&&negb(position=?current))(SourceHoistIndex.referenced lookup names).
Theorem resolved_members lookup index current names position:
 In position(resolved lookup index current names)<->
 SourceHoistNoteKnowledge.Introduced lookup index current names position.
Proof.
 unfold resolved;
 rewrite filter_In,referenced;split.
 - intros[[name[Member Found]]Eligible];apply andb_true_iff in Eligible;destruct Eligible as[Later Different].
   apply Nat.ltb_lt in Later;apply negb_true_iff in Different;apply Nat.eqb_neq in Different.
   exists name;split;[exact Member|split;[exact Found|split;assumption]].
 - intros[name[Member[Found[Later Different]]]];split.
   + exists name;split;assumption.
   + apply andb_true_iff;split;[apply Nat.ltb_lt;exact Later|apply negb_true_iff,Nat.eqb_neq;exact Different].
Qed.
Theorem edges declarations index current position:
 In position(SourceHoistIndex.edges declarations index current)<->
 SourceHoistNoteKnowledge.Introduced(SourceHoistIndex.build declarations)index current
 (SourceUsedConstants.used(nth current declarations(DeclBasis BasisFalse)))position.
Proof. apply resolved_members. Qed.

End SourceHoistNoteEdges.
Print Assumptions SourceHoistNoteEdges.edges.
