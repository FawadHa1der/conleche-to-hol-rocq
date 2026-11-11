(** Real source insertion calls give the new index and the complete
    store postcondition, including successful growth and caller restoration. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaKeyedProbe
  AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaLevelColumnPushInvoke AguaLArenaColumnWordRelation AguaLArenaLevelColumnCode AguaLArenaWordInternCode.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaTable AguaLArenaKeyedProbe AguaLArenaGrowHash
  AguaLArenaWordAppend AguaLArenaLevelColumnPushInvoke AguaLArenaColumnWordRelation AguaLArenaLevelColumnCode AguaLArenaWordInternCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelInternPush.
Local Opaque U W.
Theorem level_push_call_persistent kind schema col table p fuel name s persistent scratch d r final dd :
  SchemaWF schema -> recordWidth schema=W 1 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema -> WordColumnStore word kind schema col (W 0) (fun x=>x) fnvWord (heap s) false persistent scratch ->
  keyedProbe (slotArray schema) (heap s) (W 0) (fnvWord (locals s 0)) (locals s 0)=[W 0;W 0;locals s 5;d] ->
  dd=levelHasParam table (heap s) (locals s 0) ->
  lookup p name=Some (completeLevelColumnPush schema col table) -> step p (exec p fuel) (wordPushCall name (W 0)) s=Ok (r,final) ->
  r=Normal /\ locals final 4=count schema (heap s) (W 0) /\
  WordColumnStore word kind schema col (W 0) (fun x=>x) fnvWord (heap final) false
    (push eqb persistent (locals s 0) dd (decode (makeHandle schema (W 0) (count schema (heap s) (W 0))))) scratch.
Proof.
  intros WF Width C R S Rel Probe Derived Lookup; cbn [wordPushCall step evalArgs evalE bind].
  destruct (invoke p (exec p fuel) name [W 0;locals s 0;locals s 5] s) as [[values mid]|err] eqn:Call;
    cbn [bind]; [|discriminate].
  destruct (level_column_push_persistent p name fuel kind schema col table s (locals s 0) (locals s 5) d values mid persistent scratch
    WF Width C R S Rel Probe Lookup Call) as [Values [Locals Post]].
  rewrite Derived; subst values; intro Run; injection Run as Signal Output; subst r final.
  exact (conj eq_refl (conj eq_refl Post)).
Qed.
Theorem level_push_call_scratch kind schema col table p fuel name s on persistent scratch d r final dd :
  SchemaWF schema -> recordWidth schema=W 1 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema -> WordColumnStore word kind schema col (W 0) (fun x=>x) fnvWord (heap s) on persistent scratch ->
  keyedProbe (slotArray schema) (heap s) (W 1) (fnvWord (locals s 0)) (locals s 0)=[W 0;W 0;locals s 5;d] ->
  dd=levelHasParam table (heap s) (locals s 0) ->
  lookup p name=Some (completeLevelColumnPush schema col table) -> step p (exec p fuel) (wordPushCall name (W 1)) s=Ok (r,final) ->
  r=Normal /\ locals final 4=count schema (heap s) (W 1) /\
  WordColumnStore word kind schema col (W 0) (fun x=>x) fnvWord (heap final) on persistent
    (push eqb scratch (locals s 0) dd (decode (makeHandle schema (W 1) (count schema (heap s) (W 1))))).
Proof.
  intros WF Width C R S Rel Probe Derived Lookup; cbn [wordPushCall step evalArgs evalE bind].
  destruct (invoke p (exec p fuel) name [W 1;locals s 0;locals s 5] s) as [[values mid]|err] eqn:Call;
    cbn [bind]; [|discriminate].
  destruct (level_column_push_scratch p name fuel kind schema col table s (locals s 0) (locals s 5) d values mid on persistent scratch
    WF Width C R S Rel Probe Lookup Call) as [Values [Locals Post]].
  rewrite Derived; subst values; intro Run; injection Run as Signal Output; subst r final.
  exact (conj eq_refl (conj eq_refl Post)).
Qed.
Print Assumptions level_push_call_persistent.
Print Assumptions level_push_call_scratch.
End AguaLArenaLevelInternPush.
