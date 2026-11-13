(** Actual max/imax pair metadata, record and growth writes preserve both
    complete frontend ID tables. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaWordPushInvoke AguaLArenaWordInternCode
  AguaLArenaProtectedObservations AguaLArenaWordCallProtected AguaLArenaNameStores AguaLArenaPairColumnPushInvoke AguaLFrontAllTableFrame AguaLArenaPairColumnCallFrame AguaLArenaPackKey AguaLArenaBinaryLevelObservation AguaLArenaPackedInternCode.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaWordPushInvoke AguaLArenaWordInternCode
  AguaLArenaProtectedObservations AguaLArenaWordCallProtected AguaLArenaNameStores AguaLArenaPairColumnPushInvoke AguaLFrontAllTableFrame AguaLArenaPairColumnCallFrame AguaLArenaPackKey AguaLArenaBinaryLevelObservation AguaLArenaPackedInternCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontBinaryPushFrame.
Local Opaque U W.
Theorem front_binary_push_call_frame imax p name fuel table state tier d r final :
  U tier<2 ->
  TierLayout (constructorSchema (binaryConstructor imax)) (heap state) tier ->
  keyedProbe (slotArray (constructorSchema (binaryConstructor imax))) (heap state) tier
    (fnvPair (locals state 0) (locals state 1)) (packKey (locals state 0) (locals state 1))=[W 0;W 0;locals state 6;d] ->
  lookup p name=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) table) ->
  step p (exec p fuel) (packedPushCall name tier) state=Ok (r,final) -> r=Normal /\ FrontTablesFrame (heap state) (heap final).
Proof.
  intros Tier Layout Probe Lookup; cbn [packedPushCall step evalArgs evalE bind].
  destruct (invoke p (exec p fuel) name [tier;locals state 0;locals state 1;locals state 6] state)
    as [[values mid]|err] eqn:Call; cbn [bind]; [|discriminate].
  destruct (pair_column_call_frame p name fuel (constructorSchema (binaryConstructor imax)) (binaryColumn imax) table state tier
    (locals state 0) (locals state 1) (locals state 6) d values mid (constructor_schema_wf (binaryConstructor imax))
    ltac:(destruct imax;reflexivity) ltac:(destruct imax;discriminate) ltac:(destruct imax;discriminate)
    ltac:(destruct imax;discriminate) Tier Layout Probe Lookup Call) as [Bound Frame].
  intro Run;injection Run as Signal Output;subst r final;split;[reflexivity|].
  eapply front_tables_trans;[apply front_tables_append;exact Tier|].
  apply front_tables_array_words;apply Frame;destruct imax;discriminate.

Qed.
Print Assumptions front_binary_push_call_frame.
End AguaLFrontBinaryPushFrame.
