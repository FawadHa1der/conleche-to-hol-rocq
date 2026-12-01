(** Ordered reserved names are meanings of the actual vector cells. The range
    condition is an intermediate arithmetic fact, discharged at literal calls. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLArenaNameLevelState
 AguaLArenaNameGraphExtension AguaLFrontNameMeaning AguaLRomNamePins.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameLevelState
 AguaLArenaNameGraphExtension AguaLFrontNameMeaning AguaLRomNamePins.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLRomNamesPins.
Fixpoint NamesPinned m base names:=match names with
 |[]=>True
 |name::rest=>NamePinAt m base name/\NamesPinned m(add base(W 1))rest
 end.
Definition PinsBelow before after base:=forall index name,
 U index<U base->NamePinAt before index name->NamePinAt after index name.
Definition PinRange base count:=U base+U count<wordModulus.
Theorem pin_range_next base count:
 PinRange base count->eqb count(W 0)=false->
 U(sub count(W 1))=U count-1/\U(add base(W 1))=U base+1/\
 PinRange(add base(W 1))(sub count(W 1))/\U base<U(add base(W 1)).
Proof.
 intros Room Nonempty;unfold PinRange in *.
 pose proof(U_range base)as Base;pose proof(U_range count)as Count.
 assert(Positive:0<U count).
 { apply eqb_false in Nonempty;assert(U count<>0).
   { intro Zero;apply Nonempty,U_injective;rewrite Zero;reflexivity. }
   lia. }
 assert(Sub:U(sub count(W 1))=U count-1).
 { rewrite sub_unsigned;change((U count-1)mod wordModulus=U count-1);apply Z.mod_small;lia. }
 assert(Add:U(add base(W 1))=U base+1).
 { rewrite add_unsigned;change((U base+1)mod wordModulus=U base+1);apply Z.mod_small;lia. }
 rewrite Sub,Add;repeat split;lia.
Qed.
Theorem name_pins_read_frame names names' levels levels' before after:
 NameLevelState names levels before->NameLevelState names' levels' after->NameViewsExtend names names'->
 words after(tier0 128)=words before(tier0 128)->
 forall index name,NamePinAt before index name->NamePinAt after index name.
Proof.
 intros Before After Views Words index name Meaning.
 exact(name_pin_extend names names' levels levels' before after index name Before After Views
 ltac:(unfold readWord;rewrite Words;reflexivity)Meaning).
Qed.
Theorem pins_below_store names levels m base value:
 NameLevelState names levels m->PinsBelow m(set64 m(tier0 128)base value)base.
Proof.
 intros Shared index name Below Meaning;apply(name_pin_store_other names levels m base value index name Shared);[|exact Meaning].
 intro Same;subst index;lia.
Qed.
End AguaLRomNamesPins.
Print Assumptions AguaLRomNamesPins.pin_range_next.
Print Assumptions AguaLRomNamesPins.pins_below_store.
