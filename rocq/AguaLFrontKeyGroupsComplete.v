(** Checked physical-read certificates for all six pinned key classifier
    decision trees. Length tests establish every reached byte offset. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontKeyDecision AguaLFrontDecisionComplete
 AguaLFrontKeyDecisionBounds AguaLFrontKeyGroup1 AguaLFrontKeyGroup2 AguaLFrontKeyGroup3
 AguaLFrontKeyGroup4 AguaLFrontKeyGroup5 AguaLFrontKeyGroup6.
Import ListNotations X64Words AguaL AguaLFrontKeyDecision AguaLFrontDecisionComplete AguaLFrontKeyDecisionBounds.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontKeyGroupsComplete.
Lemma group1_checked:keyDecisionBound 0 AguaLFrontKeyGroup1.groupDecision=true.
Proof. vm_compute;reflexivity. Qed.
Theorem group1_complete p fuel name s index count first:
 lookup p name=Some AguaLFrontKeyGroup1.exactKeyGroup ->
 U index+U count<Z.of_nat(List.length(bytes(heap s)243)) ->
 invoke p(exec p(Datatypes.S fuel))name[index;count;first]s=
 Ok([AguaLFrontKeyGroup1.groupValue(heap s)index count first],s).
Proof.
 intros Lookup Span;apply(@decision_invoke_complete p fuel name AguaLFrontKeyGroup1.exactKeyGroup
  AguaLFrontKeyGroup1.groupDecision[index;count;first]s Lookup eq_refl).
 apply key_decision_safe;[exact group1_checked|exact Span].
Qed.
Lemma group2_checked:keyDecisionBound 0 AguaLFrontKeyGroup2.groupDecision=true.
Proof. vm_compute;reflexivity. Qed.
Theorem group2_complete p fuel name s index count first:
 lookup p name=Some AguaLFrontKeyGroup2.exactKeyGroup ->
 U index+U count<Z.of_nat(List.length(bytes(heap s)243)) ->
 invoke p(exec p(Datatypes.S fuel))name[index;count;first]s=
 Ok([AguaLFrontKeyGroup2.groupValue(heap s)index count first],s).
Proof.
 intros Lookup Span;apply(@decision_invoke_complete p fuel name AguaLFrontKeyGroup2.exactKeyGroup
  AguaLFrontKeyGroup2.groupDecision[index;count;first]s Lookup eq_refl).
 apply key_decision_safe;[exact group2_checked|exact Span].
Qed.
Lemma group3_checked:keyDecisionBound 0 AguaLFrontKeyGroup3.groupDecision=true.
Proof. vm_compute;reflexivity. Qed.
Theorem group3_complete p fuel name s index count first:
 lookup p name=Some AguaLFrontKeyGroup3.exactKeyGroup ->
 U index+U count<Z.of_nat(List.length(bytes(heap s)243)) ->
 invoke p(exec p(Datatypes.S fuel))name[index;count;first]s=
 Ok([AguaLFrontKeyGroup3.groupValue(heap s)index count first],s).
Proof.
 intros Lookup Span;apply(@decision_invoke_complete p fuel name AguaLFrontKeyGroup3.exactKeyGroup
  AguaLFrontKeyGroup3.groupDecision[index;count;first]s Lookup eq_refl).
 apply key_decision_safe;[exact group3_checked|exact Span].
Qed.
Lemma group4_checked:keyDecisionBound 0 AguaLFrontKeyGroup4.groupDecision=true.
Proof. vm_compute;reflexivity. Qed.
Theorem group4_complete p fuel name s index count first:
 lookup p name=Some AguaLFrontKeyGroup4.exactKeyGroup ->
 U index+U count<Z.of_nat(List.length(bytes(heap s)243)) ->
 invoke p(exec p(Datatypes.S fuel))name[index;count;first]s=
 Ok([AguaLFrontKeyGroup4.groupValue(heap s)index count first],s).
Proof.
 intros Lookup Span;apply(@decision_invoke_complete p fuel name AguaLFrontKeyGroup4.exactKeyGroup
  AguaLFrontKeyGroup4.groupDecision[index;count;first]s Lookup eq_refl).
 apply key_decision_safe;[exact group4_checked|exact Span].
Qed.
Lemma group5_checked:keyDecisionBound 0 AguaLFrontKeyGroup5.groupDecision=true.
Proof. vm_compute;reflexivity. Qed.
Theorem group5_complete p fuel name s index count first:
 lookup p name=Some AguaLFrontKeyGroup5.exactKeyGroup ->
 U index+U count<Z.of_nat(List.length(bytes(heap s)243)) ->
 invoke p(exec p(Datatypes.S fuel))name[index;count;first]s=
 Ok([AguaLFrontKeyGroup5.groupValue(heap s)index count first],s).
Proof.
 intros Lookup Span;apply(@decision_invoke_complete p fuel name AguaLFrontKeyGroup5.exactKeyGroup
  AguaLFrontKeyGroup5.groupDecision[index;count;first]s Lookup eq_refl).
 apply key_decision_safe;[exact group5_checked|exact Span].
Qed.
Lemma group6_checked:keyDecisionBound 0 AguaLFrontKeyGroup6.groupDecision=true.
Proof. vm_compute;reflexivity. Qed.
Theorem group6_complete p fuel name s index count first:
 lookup p name=Some AguaLFrontKeyGroup6.exactKeyGroup ->
 U index+U count<Z.of_nat(List.length(bytes(heap s)243)) ->
 invoke p(exec p(Datatypes.S fuel))name[index;count;first]s=
 Ok([AguaLFrontKeyGroup6.groupValue(heap s)index count first],s).
Proof.
 intros Lookup Span;apply(@decision_invoke_complete p fuel name AguaLFrontKeyGroup6.exactKeyGroup
  AguaLFrontKeyGroup6.groupDecision[index;count;first]s Lookup eq_refl).
 apply key_decision_safe;[exact group6_checked|exact Span].
Qed.
End AguaLFrontKeyGroupsComplete.
Print Assumptions AguaLFrontKeyGroupsComplete.group6_complete.
