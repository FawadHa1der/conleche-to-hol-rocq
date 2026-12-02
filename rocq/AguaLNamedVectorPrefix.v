(** An earlier allocated name slice remains valid when a later allocation
    retains its actual workspace prefix and canonical name-store frame. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLArenaNameStores
 AguaLFrontNameMeaning AguaLPinVectorMeaning AguaLHoistFrame AguaLHoistNamesFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameStores
 AguaLFrontNameMeaning AguaLPinVectorMeaning AguaLHoistFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLNamedVectorPrefix.
Local Opaque U W add readWord.
Theorem preserved graph before after base frontier names:
 NameStores graph before->HoistFrame before after->NamedVector before base names->
 U base+Z.of_nat(List.length names)<=U frontier->
 (forall address,U address<U frontier->readWord after(tier0 200)address=readWord before(tier0 200)address)->
 NamedVector after base names.
Proof.
 intros Stores Frame Vector End Prefix position selected Found.
 assert(Index:(position<List.length names)%nat).
 { apply nth_error_Some;rewrite Found;discriminate. }
 apply Nat2Z.inj_lt in Index.
 pose proof(U_range base)as Base;pose proof(U_range frontier)as Frontier.
 assert(Address:U(add base(W(Z.of_nat position)))=U base+Z.of_nat position).
 { rewrite add_unsigned,U_W.
   rewrite(Z.mod_small(Z.of_nat position)wordModulus)by lia;apply Z.mod_small;lia. }
 rewrite(Prefix(add base(W(Z.of_nat position)))ltac:(rewrite Address;lia)).
 exact(AguaLHoistNamesFrame.name graph before after _ selected Frame Stores(Vector position selected Found)).
Qed.
End AguaLNamedVectorPrefix.
Print Assumptions AguaLNamedVectorPrefix.preserved.
