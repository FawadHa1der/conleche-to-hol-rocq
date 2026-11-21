(** Actual constructor flag initialization: successful checked stores expose
    their exact memory, bounds and unchanged caller locals. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveObjectListCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveObjectListCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveObjectListFlags.
Definition indObjectFlagsMemory m kind block:=if eqb kind(W 1)then
 set64(set64 m(tier0 70)(add block(W 6))(W 0))(tier0 70)(add block(W 8))(W 0)else m.
Local Opaque U W add bound set64 eqb.
Theorem ind_object_flags p k s signal final:
 step p k indObjectListFlags s=Ok(signal,final)->
 signal=Normal/\final=State(indObjectFlagsMemory(heap s)(locals s 1)(locals s 7))(locals s)/\
 WordStoreFrame[70]%nat(heap s)(heap final)/\
 (eqb(locals s 1)(W 1)=true->
 bound(add(locals s 7)(W 6))(words(heap s)(tier0 70))=true/\
 bound(add(locals s 7)(W 8))(words(set64(heap s)(tier0 70)(add(locals s 7)(W 6))(W 0))(tier0 70))=true).
Proof.
 intro Run;cbn[indObjectListFlags step evalC evalCmp evalE evalBin bind]in Run.
 unfold indObjectFlagsMemory;destruct(eqb(locals s 1)(W 1))eqn:Constructor;cbn[bind]in Run.
 - destruct(bound(add(locals s 7)(W 6))(words(heap s)(tier0 70)))eqn:First;cbn[bind]in Run;[|discriminate].
   cbn[step evalE evalBin bind setHeap heap locals]in Run.
   destruct(bound(add(locals s 7)(W 8))(words(set64(heap s)(tier0 70)(add(locals s 7)(W 6))(W 0))(tier0 70)))eqn:Second;
   cbn[bind]in Run;[|discriminate].
   injection Run as Signal Final;subst signal final;split;[reflexivity|split;[reflexivity|split]].
   + eapply word_store_trans;apply word_store_write;left;reflexivity.
   + intros _;split;reflexivity.
 - injection Run as Signal Final;subst signal final;split;[reflexivity|split;[destruct s;reflexivity|split;[apply word_store_refl|]]].
   discriminate.
Qed.
End AguaLFrontInductiveObjectListFlags.
Print Assumptions AguaLFrontInductiveObjectListFlags.ind_object_flags.
