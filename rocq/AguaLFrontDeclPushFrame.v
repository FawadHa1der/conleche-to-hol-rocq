(** The physical declaration append changes only array 67 and preserves
    every allocation size, all input bytes, globals, and other word arrays. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import AguaL AguaLBceState AguaLArenaWriteRecord AguaLFrontDeclPushCode.
Import AguaL AguaLBceState AguaLArenaWriteRecord AguaLFrontDeclPushCode.
Unset Implicit Arguments.
Module AguaLFrontDeclPushFrame.
Theorem decl_push_other m count kind name ps pc ty value hint height a:a<>tier0 67->
 words(declPushMemory m count kind name ps pc ty value hint height)a=words m a.
Proof. intro Other;unfold declPushMemory;repeat rewrite words_set64_other by exact Other;reflexivity. Qed.
Theorem decl_push_sizes m count kind name ps pc ty value hint height a:
 List.length(words(declPushMemory m count kind name ps pc ty value hint height)a)=List.length(words m a).
Proof. unfold declPushMemory;repeat rewrite size_set64;reflexivity. Qed.
Theorem decl_push_bytes m count kind name ps pc ty value hint height a:
 bytes(declPushMemory m count kind name ps pc ty value hint height)a=bytes m a.
Proof. reflexivity. Qed.
Theorem decl_push_globals m count kind name ps pc ty value hint height g:
 globals(declPushMemory m count kind name ps pc ty value hint height)g=globals m g.
Proof. reflexivity. Qed.
End AguaLFrontDeclPushFrame.
Print Assumptions AguaLFrontDeclPushFrame.decl_push_other.
