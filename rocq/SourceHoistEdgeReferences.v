(** The exact source hoist graph depends only on structural reference
    membership, not on traversal order or duplicate references. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax SourceHoistIndex SourceUsedConstants SourceUsedConstantsSequence SourceUsedConstantsDeclarations.
Import ListNotations SourceHoistIndex SourceUsedConstantsSequence SourceUsedConstantsDeclarations.
Unset Implicit Arguments.
Module SourceHoistEdgeReferences.
Theorem referenced_member index names position:
 In position(referenced index names)<->exists name,In name names/\get index name=Some position.
Proof.
 induction names as[|name rest IH];cbn[referenced].
 - split;[contradiction|intros[key[Member Found]];contradiction].
 - destruct(get index name)as[found|]eqn:Found;cbn[In];rewrite IH.
   + split.
     * intros[Same|[key[Member Lookup]]];[subst found;exists name;split;[left;reflexivity|exact Found]|exists key;split;[right;exact Member|exact Lookup]].
     * intros[key[[Same|Member]Lookup]];[subst key;rewrite Found in Lookup;injection Lookup as Same;left;exact Same|right;exists key;exact(conj Member Lookup)].
   + split.
     * intros[key[Member Lookup]];exists key;split;[right;exact Member|exact Lookup].
     * intros[key[[Same|Member]Lookup]];[subst key;rewrite Found in Lookup;discriminate|exists key;exact(conj Member Lookup)].
Qed.
Theorem edges_membership declarations index current chosen:
 In chosen(edges declarations index current)<->
 index<chosen/\chosen<>current/\exists name,
 In name(referencesMany(declarationExpressions(nth current declarations(DeclBasis BasisFalse))))/\
 get(build declarations)name=Some chosen.
Proof.
 unfold edges;rewrite filter_In,referenced_member,andb_true_iff,Nat.ltb_lt,negb_true_iff,Nat.eqb_neq.
 split.
 - intros[[name[Member Found]][Later Other]];split;[exact Later|split;[exact Other|exists name]].
   split;[apply SourceUsedConstantsDeclarations.exact_membership;exact Member|exact Found].
 - intros[Later[Other[name[Member Found]]]];split;[exists name;split;[apply SourceUsedConstantsDeclarations.exact_membership;exact Member|exact Found]|exact(conj Later Other)].
Qed.
End SourceHoistEdgeReferences.
Print Assumptions SourceHoistEdgeReferences.edges_membership.
