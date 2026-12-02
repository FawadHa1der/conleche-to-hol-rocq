(** The ordered raw RHS readbacks and decoded rule RHSs have the same
    concatenated reference list, hence the same dependency membership. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceUsedConstantsReferences SourceUsedConstantsSequence.
Import ListNotations SourceUsedConstantsReferences SourceUsedConstantsSequence.
Unset Implicit Arguments.
Module AguaLHoistRuleReferences.
Theorem sequence expressions rules:
 Forall2(fun expression rule=>references expression=references(rr_rhs rule))expressions rules->
 referencesMany expressions=referencesMany(map rr_rhs rules).
Proof.
 intro Readbacks;induction Readbacks;[reflexivity|].
 cbn[referencesMany map concat];rewrite H;change(references(rr_rhs y)++referencesMany l=references(rr_rhs y)++referencesMany(map rr_rhs l')).
 rewrite IHReadbacks;reflexivity.
Qed.
End AguaLHoistRuleReferences.
Print Assumptions AguaLHoistRuleReferences.sequence.
