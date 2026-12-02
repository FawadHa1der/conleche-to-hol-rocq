(** Readback of checked ordered workspace writes. Nonwrapping allocation
    separates the addresses; distinct semantic names are not assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLPinVectorWrites.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLPinVectorWrites.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPinVectorRead.
Theorem address_unsigned base offset:
 U base+Z.of_nat offset<wordModulus->
 U(address base offset)=U base+Z.of_nat offset.
Proof.
 intro Room;destruct offset as[|offset];[cbn[address];lia|].
 change(U(add base(W(Z.of_nat(Datatypes.S offset))))=U base+Z.of_nat(Datatypes.S offset)).
 assert(Index:U(W(Z.of_nat(Datatypes.S offset)))=Z.of_nat(Datatypes.S offset)).
 { rewrite U_W;apply Z.mod_small;pose proof(U_range base);lia. }
 rewrite add_unsigned,Index.
 apply Z.mod_small;pose proof(U_range base);lia.
Qed.
Theorem address_distinct base left right:
 U base+Z.of_nat left<wordModulus->U base+Z.of_nat right<wordModulus->
 left<>right->address base left<>address base right.
Proof.
 intros Left Right Different Same;apply(f_equal U)in Same.
 rewrite(address_unsigned base left Left),(address_unsigned base right Right)in Same.
 apply Different;lia.
Qed.
Local Opaque U W add readWord set64 bound.
Theorem outside base offset values before after query:
 Writes base offset values before after->
 (forall position,(offset<=position<offset+List.length values)%nat->address base position<>query)->
 readWord after(tier0 200)query=readWord before(tier0 200)query.
Proof.
 intro Run;induction Run as[offset m|offset value values before after Bound Tail IH];intro Apart.
 - reflexivity.
 - rewrite IH.
   + apply read_word_set64_index;exact(Apart offset ltac:(cbn[List.length];lia)).
   + intros position Range;exact(Apart position ltac:(cbn[List.length];lia)).
Qed.
Theorem read base offset values before after position value:
 Writes base offset values before after->
 U base+Z.of_nat(offset+List.length values)<=wordModulus->
 nth_error values position=Some value->
 readWord after(tier0 200)(address base(offset+position))=value.
Proof.
 intro Run;revert position value.
 induction Run as[offset m|offset first values before after Bound Tail IH];intros position value Room Found.
 - destruct position;discriminate.
 - destruct position as[|position].
   + injection Found as Value;subst value;rewrite Nat.add_0_r.
     rewrite(outside base(Datatypes.S offset)values(set64 before(tier0 200)(address base offset)first)after
       (address base offset)Tail).
     * rewrite read_word_set64,eqb_refl,Bound;reflexivity.
     * intros index Range;apply(address_distinct base index offset);cbn[List.length]in Room;lia.
   + replace(offset+Datatypes.S position)%nat with(Datatypes.S offset+position)%nat by lia.
     apply(IH position value).
     * replace(Datatypes.S offset+List.length values)%nat with(offset+List.length(first::values))%nat by(cbn[List.length];lia).
       exact Room.
     * exact Found.
Qed.
End AguaLPinVectorRead.
Print Assumptions AguaLPinVectorRead.read.
