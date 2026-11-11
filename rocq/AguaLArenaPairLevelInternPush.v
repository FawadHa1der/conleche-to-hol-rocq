(** Real source insertion calls give the new index and the complete
    store postcondition, including successful growth and caller restoration. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaKeyedProbe
  AguaLArenaGrowHash AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaPackKey AguaLArenaPairColumnPushInvoke AguaLArenaColumnPackedRelation AguaLArenaPairColumnCode AguaLArenaPackedInternCode.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaKeyedProbe AguaLArenaGrowHash
  AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaPackKey AguaLArenaPairColumnPushInvoke AguaLArenaColumnPackedRelation AguaLArenaPairColumnCode AguaLArenaPackedInternCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPairLevelInternPush.
Local Opaque U W.
Theorem pair_level_push_call_persistent kind schema col table p fuel name s persistent scratch d r final dd :
  SchemaWF schema -> recordWidth schema=W 1 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema -> U (locals s 0)<4294967296 -> U (locals s 1)<4294967296 -> PackedColumnStore word kind schema col (W 0) (fun x=>x) fnvPair (heap s) false persistent scratch ->
  keyedProbe (slotArray schema) (heap s) (W 0) (fnvPair (locals s 0) (locals s 1)) (packKey (locals s 0) (locals s 1))=[W 0;W 0;locals s 6;d] ->
  dd=pairHasParam table (heap s) (locals s 0) (locals s 1) ->
  lookup p name=Some (completePairColumnPush schema col table) -> step p (exec p fuel) (packedPushCall name (W 0)) s=Ok (r,final) ->
  r=Normal /\ locals final 5=count schema (heap s) (W 0) /\
  PackedColumnStore word kind schema col (W 0) (fun x=>x) fnvPair (heap final) false
    (push pairEq persistent (locals s 0,locals s 1) dd (decode (makeHandle schema (W 0) (count schema (heap s) (W 0))))) scratch.
Proof.
  intros WF Width C R S A B Rel Probe Derived Lookup; cbn [packedPushCall step evalArgs evalE bind].
  destruct (invoke p (exec p fuel) name [W 0;locals s 0;locals s 1;locals s 6] s) as [[values mid]|err] eqn:Call;
    cbn [bind]; [|discriminate].
  destruct (pair_column_push_persistent p name fuel kind schema col table s (locals s 0) (locals s 1) (locals s 6) d values mid persistent scratch
    WF Width A B C R S Rel Probe Lookup Call) as [Values [Locals Post]].
  rewrite Derived; subst values; intro Run; injection Run as Signal Output; subst r final.
  exact (conj eq_refl (conj eq_refl Post)).
Qed.
Theorem pair_level_push_call_scratch kind schema col table p fuel name s on persistent scratch d r final dd :
  SchemaWF schema -> recordWidth schema=W 1 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema -> U (locals s 0)<4294967296 -> U (locals s 1)<4294967296 -> PackedColumnStore word kind schema col (W 0) (fun x=>x) fnvPair (heap s) on persistent scratch ->
  keyedProbe (slotArray schema) (heap s) (W 1) (fnvPair (locals s 0) (locals s 1)) (packKey (locals s 0) (locals s 1))=[W 0;W 0;locals s 6;d] ->
  dd=pairHasParam table (heap s) (locals s 0) (locals s 1) ->
  lookup p name=Some (completePairColumnPush schema col table) -> step p (exec p fuel) (packedPushCall name (W 1)) s=Ok (r,final) ->
  r=Normal /\ locals final 5=count schema (heap s) (W 1) /\
  PackedColumnStore word kind schema col (W 0) (fun x=>x) fnvPair (heap final) on persistent
    (push pairEq scratch (locals s 0,locals s 1) dd (decode (makeHandle schema (W 1) (count schema (heap s) (W 1))))).
Proof.
  intros WF Width C R S A B Rel Probe Derived Lookup; cbn [packedPushCall step evalArgs evalE bind].
  destruct (invoke p (exec p fuel) name [W 1;locals s 0;locals s 1;locals s 6] s) as [[values mid]|err] eqn:Call;
    cbn [bind]; [|discriminate].
  destruct (pair_column_push_scratch p name fuel kind schema col table s (locals s 0) (locals s 1) (locals s 6) d values mid on persistent scratch
    WF Width A B C R S Rel Probe Lookup Call) as [Values [Locals Post]].
  rewrite Derived; subst values; intro Run; injection Run as Signal Output; subst r final.
  exact (conj eq_refl (conj eq_refl Post)).
Qed.
Print Assumptions pair_level_push_call_persistent.
Print Assumptions pair_level_push_call_scratch.
End AguaLArenaPairLevelInternPush.
