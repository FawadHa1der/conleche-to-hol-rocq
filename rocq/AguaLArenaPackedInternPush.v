(** Real source insertion calls give the new index and the complete
    store postcondition, including successful growth and caller restoration. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaKeyedProbe
  AguaLArenaGrowHash AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaPackKey AguaLArenaPackedPushInvoke AguaLArenaPackedInternCode.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaKeyedProbe AguaLArenaGrowHash
  AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaPackKey AguaLArenaPackedPushInvoke AguaLArenaPackedInternCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPackedInternPush.
Local Opaque U W.
Theorem packed_push_call_persistent D kind schema p fuel name s persistent scratch d r final dd :
  SchemaWF schema -> recordWidth schema=W 1 -> U (locals s 0)<4294967296 -> U (locals s 1)<4294967296 -> PairStore D kind schema (packedFieldLow schema) (packedFieldHigh schema) fnvPair (heap s) false persistent scratch ->
  keyedProbe (slotArray schema) (heap s) (W 0) (fnvPair (locals s 0) (locals s 1)) (packKey (locals s 0) (locals s 1))=[W 0;W 0;locals s 6;d] ->
  lookup p name=Some (completePackedPush schema) -> step p (exec p fuel) (packedPushCall name (W 0)) s=Ok (r,final) ->
  r=Normal /\ locals final 5=count schema (heap s) (W 0) /\
  PairStore D kind schema (packedFieldLow schema) (packedFieldHigh schema) fnvPair (heap final) false
    (push pairEq persistent (locals s 0,locals s 1) dd (decode (makeHandle schema (W 0) (count schema (heap s) (W 0))))) scratch.
Proof.
  intros WF Width A B Rel Probe Lookup; cbn [packedPushCall step evalArgs evalE bind].
  destruct (invoke p (exec p fuel) name [W 0;locals s 0;locals s 1;locals s 6] s) as [[values mid]|err] eqn:Call;
    cbn [bind]; [|discriminate].
  destruct (packed_push_persistent p name fuel D kind schema s (locals s 0) (locals s 1) (locals s 6) d dd values mid persistent scratch
    WF Width A B Rel Probe Lookup Call) as [Values [Locals Post]].
  subst values; intro Run; injection Run as Signal Output; subst r final.
  exact (conj eq_refl (conj eq_refl Post)).
Qed.
Theorem packed_push_call_scratch D kind schema p fuel name s on persistent scratch d r final dd :
  SchemaWF schema -> recordWidth schema=W 1 -> U (locals s 0)<4294967296 -> U (locals s 1)<4294967296 -> PairStore D kind schema (packedFieldLow schema) (packedFieldHigh schema) fnvPair (heap s) on persistent scratch ->
  keyedProbe (slotArray schema) (heap s) (W 1) (fnvPair (locals s 0) (locals s 1)) (packKey (locals s 0) (locals s 1))=[W 0;W 0;locals s 6;d] ->
  lookup p name=Some (completePackedPush schema) -> step p (exec p fuel) (packedPushCall name (W 1)) s=Ok (r,final) ->
  r=Normal /\ locals final 5=count schema (heap s) (W 1) /\
  PairStore D kind schema (packedFieldLow schema) (packedFieldHigh schema) fnvPair (heap final) on persistent
    (push pairEq scratch (locals s 0,locals s 1) dd (decode (makeHandle schema (W 1) (count schema (heap s) (W 1))))).
Proof.
  intros WF Width A B Rel Probe Lookup; cbn [packedPushCall step evalArgs evalE bind].
  destruct (invoke p (exec p fuel) name [W 1;locals s 0;locals s 1;locals s 6] s) as [[values mid]|err] eqn:Call;
    cbn [bind]; [|discriminate].
  destruct (packed_push_scratch p name fuel D kind schema s (locals s 0) (locals s 1) (locals s 6) d dd values mid on persistent scratch
    WF Width A B Rel Probe Lookup Call) as [Values [Locals Post]].
  subst values; intro Run; injection Run as Signal Output; subst r final.
  exact (conj eq_refl (conj eq_refl Post)).
Qed.
Print Assumptions packed_push_call_persistent.
Print Assumptions packed_push_call_scratch.
End AguaLArenaPackedInternPush.
