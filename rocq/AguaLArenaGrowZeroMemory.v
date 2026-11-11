(** Exact observations of the zero loop's stores, including every unchanged
    array and all byte/global storage. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaGrowZeroCode.
Import ListNotations X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaGrowZeroCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowZeroMemory.
Local Opaque U W add.
Theorem zero_stores_size sa offsets m t x a :
  List.length (words (zeroStoresMem sa m t x offsets) a)=List.length (words m a).
Proof. revert m; induction offsets; intro m; [reflexivity|cbn [zeroStoresMem]; rewrite IHoffsets,size_set64; reflexivity]. Qed.
Theorem zero_stores_bytes sa offsets m t x a :
  bytes (zeroStoresMem sa m t x offsets) a=bytes m a.
Proof. revert m; induction offsets; intro m; [reflexivity|cbn [zeroStoresMem]; rewrite IHoffsets; reflexivity]. Qed.
Theorem zero_stores_globals sa offsets m t x g :
  globals (zeroStoresMem sa m t x offsets) g=globals m g.
Proof. revert m; induction offsets; intro m; [reflexivity|cbn [zeroStoresMem]; rewrite IHoffsets; reflexivity]. Qed.

Definition zeroHits x offsets q := existsb (fun n=>eqb (zeroAddressWord x n) q) offsets.
Theorem zero_stores_read sa offsets m t x a q :
  (forall n,In n offsets -> bound (zeroAddressWord x n) (words m (tierA sa t))=true) ->
  readWord (zeroStoresMem sa m t x offsets) a q=
    if tierEq a (tierA sa t) && zeroHits x offsets q then W 0 else readWord m a q.
Proof.
  revert m; induction offsets as [|n ns IH]; intros m Bounds; [cbn [zeroStoresMem zeroHits existsb]; now rewrite andb_false_r|].
  cbn [zeroStoresMem]; rewrite IH.
  - rewrite read_word_set64,(Bounds n (or_introl eq_refl)).
    unfold zeroHits; cbn [existsb]; destruct (tierEq a (tierA sa t)),
      (eqb (zeroAddressWord x n) q),(existsb (fun n=>eqb (zeroAddressWord x n) q) ns); reflexivity.
  - intros j J; unfold bound; rewrite size_set64; apply Bounds; right; exact J.
Qed.
Print Assumptions zero_stores_read.
End AguaLArenaGrowZeroMemory.
