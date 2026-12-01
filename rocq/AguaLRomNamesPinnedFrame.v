(** Earlier reserved pin ranges survive a later traversal whose first write
    is strictly above every earlier position. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLRomNamePins AguaLRomNamesPins.
Import ListNotations X64Words AguaL AguaLRomNamePins AguaLRomNamesPins.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLRomNamesPinnedFrame.
Theorem names_pinned_below before after base names limit:
 U base+Z.of_nat(List.length names)<=U limit->PinsBelow before after limit->
 NamesPinned before base names->NamesPinned after base names.
Proof.
 revert base;induction names as[|name rest IH];intros base Bound Below Pinned;[exact I|].
 destruct Pinned as[Head Tail];split.
 - apply(Below base name);[cbn[List.length]in Bound;lia|exact Head].
 - apply IH;[|exact Below|exact Tail].
   assert(Add:U(add base(W 1))=U base+1).
   { rewrite add_unsigned;change((U base+1)mod wordModulus=U base+1);apply Z.mod_small.
     pose proof(U_range base);pose proof(U_range limit);cbn[List.length]in Bound;lia. }
   rewrite Add;cbn[List.length]in Bound;lia.
Qed.
End AguaLRomNamesPinnedFrame.
Print Assumptions AguaLRomNamesPinnedFrame.names_pinned_below.
