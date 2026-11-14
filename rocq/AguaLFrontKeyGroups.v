(** The actual six classifier callees and exact dispatcher order. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontKeyDecision AguaLFrontKeyDispatchCode
 AguaLFrontKeyGroup1 AguaLFrontKeyGroup2 AguaLFrontKeyGroup3 AguaLFrontKeyGroup4 AguaLFrontKeyGroup5 AguaLFrontKeyGroup6.
Import ListNotations X64Words AguaL AguaLFrontKeyDecision AguaLFrontKeyDispatchCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontKeyGroups.
Definition frontKeyGroups := [
 KeyGroup [105;100] "key_at_g1" AguaLFrontKeyGroup1.groupDecision;
 KeyGroup [110;104;111] "key_at_g2" AguaLFrontKeyGroup2.groupDecision;
 KeyGroup [115;116;113] "key_at_g3" AguaLFrontKeyGroup3.groupDecision;
 KeyGroup [114;118;107;117] "key_at_g4" AguaLFrontKeyGroup4.groupDecision;
 KeyGroup [112;108;99] "key_at_g5" AguaLFrontKeyGroup5.groupDecision;
 KeyGroup [97;98;109;102] "key_at_g6" AguaLFrontKeyGroup6.groupDecision].
Definition frontKeyAt := exactKeyAt frontKeyGroups.
Theorem front_groups_ready p :
 lookup p "key_at_g1"=Some AguaLFrontKeyGroup1.exactKeyGroup ->
 lookup p "key_at_g2"=Some AguaLFrontKeyGroup2.exactKeyGroup ->
 lookup p "key_at_g3"=Some AguaLFrontKeyGroup3.exactKeyGroup ->
 lookup p "key_at_g4"=Some AguaLFrontKeyGroup4.exactKeyGroup ->
 lookup p "key_at_g5"=Some AguaLFrontKeyGroup5.exactKeyGroup ->
 lookup p "key_at_g6"=Some AguaLFrontKeyGroup6.exactKeyGroup -> groupsReady p frontKeyGroups.
Proof.
 intros;unfold groupsReady,frontKeyGroups;repeat constructor;cbn [groupName groupTree];auto using
 AguaLFrontKeyGroup1.group_shape,AguaLFrontKeyGroup2.group_shape,AguaLFrontKeyGroup3.group_shape,
 AguaLFrontKeyGroup4.group_shape,AguaLFrontKeyGroup5.group_shape,AguaLFrontKeyGroup6.group_shape.
Qed.
End AguaLFrontKeyGroups.
