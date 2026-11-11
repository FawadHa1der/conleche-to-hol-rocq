(** Real source insertion calls give the new index and the complete
    store postcondition, including successful growth and caller restoration. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaKeyedProbe
  AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaWordPushInvoke AguaLArenaWordInternCode.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaKeyedProbe AguaLArenaGrowHash
  AguaLArenaWordAppend AguaLArenaWordPushInvoke AguaLArenaWordInternCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaWordInternPush.
Local Opaque U W.
Theorem word_push_call_persistent D kind schema p fuel name s persistent scratch d r final dd :
  SchemaWF schema -> recordWidth schema=W 1 -> WordStore D kind schema fnvWord (heap s) false persistent scratch ->
  keyedProbe (slotArray schema) (heap s) (W 0) (fnvWord (locals s 0)) (locals s 0)=[W 0;W 0;locals s 5;d] ->
  lookup p name=Some (completeWordPush schema) -> step p (exec p fuel) (wordPushCall name (W 0)) s=Ok (r,final) ->
  r=Normal /\ locals final 4=count schema (heap s) (W 0) /\
  WordStore D kind schema fnvWord (heap final) false
    (push eqb persistent (locals s 0) dd (decode (makeHandle schema (W 0) (count schema (heap s) (W 0))))) scratch.
Proof.
  intros WF Width Rel Probe Lookup; cbn [wordPushCall step evalArgs evalE bind].
  destruct (invoke p (exec p fuel) name [W 0;locals s 0;locals s 5] s) as [[values mid]|err] eqn:Call;
    cbn [bind]; [|discriminate].
  destruct (word_push_persistent p name fuel D kind schema s (locals s 0) (locals s 5) d dd values mid persistent scratch
    WF Width Rel Probe Lookup Call) as [Values [Locals Post]].
  subst values; intro Run; injection Run as Signal Output; subst r final.
  exact (conj eq_refl (conj eq_refl Post)).
Qed.
Theorem word_push_call_scratch D kind schema p fuel name s on persistent scratch d r final dd :
  SchemaWF schema -> recordWidth schema=W 1 -> WordStore D kind schema fnvWord (heap s) on persistent scratch ->
  keyedProbe (slotArray schema) (heap s) (W 1) (fnvWord (locals s 0)) (locals s 0)=[W 0;W 0;locals s 5;d] ->
  lookup p name=Some (completeWordPush schema) -> step p (exec p fuel) (wordPushCall name (W 1)) s=Ok (r,final) ->
  r=Normal /\ locals final 4=count schema (heap s) (W 1) /\
  WordStore D kind schema fnvWord (heap final) on persistent
    (push eqb scratch (locals s 0) dd (decode (makeHandle schema (W 1) (count schema (heap s) (W 1))))).
Proof.
  intros WF Width Rel Probe Lookup; cbn [wordPushCall step evalArgs evalE bind].
  destruct (invoke p (exec p fuel) name [W 1;locals s 0;locals s 5] s) as [[values mid]|err] eqn:Call;
    cbn [bind]; [|discriminate].
  destruct (word_push_scratch p name fuel D kind schema s (locals s 0) (locals s 5) d dd values mid on persistent scratch
    WF Width Rel Probe Lookup Call) as [Values [Locals Post]].
  subst values; intro Run; injection Run as Signal Output; subst r final.
  exact (conj eq_refl (conj eq_refl Post)).
Qed.
Print Assumptions word_push_call_persistent.
Print Assumptions word_push_call_scratch.
End AguaLArenaWordInternPush.
