(** The actual declaration count limit prevents every row address and the
    count increment from wrapping. Capacity is derived from the real guard. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontDeclPushCode.
Import X64Words AguaL AguaLFrontDeclPushCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclPushGeometry.
Definition declField count field:=add(declRowBase count)(W field).
Local Opaque U W add mul.
Theorem decl_base_unsigned count:U count<1152921504606846976->U(declRowBase count)=1+8*U count.
Proof.
 intro Small;pose proof(U_range count)as Range;unfold declRowBase;rewrite add_unsigned,mul_unsigned.
 change(U(W 1))with 1;change(U(W 8))with 8.
 assert(Product:(U count*8)mod wordModulus=U count*8).
 { apply Z.mod_small;unfold wordModulus;lia. }
 rewrite Product,Z.mod_small;unfold wordModulus;lia.
Qed.
Theorem decl_field_unsigned count field:U count<1152921504606846976->0<=field<=8->
 U(declField count field)=1+8*U count+field.
Proof.
 intros Small Field;pose proof(U_range count)as Range;unfold declField;rewrite add_unsigned,decl_base_unsigned by exact Small.
 rewrite U_W;rewrite(Z.mod_small field wordModulus)by(unfold wordModulus;lia).
 apply Z.mod_small;unfold wordModulus;lia.
Qed.
Theorem decl_field_header count field:U count<1152921504606846976->0<=field<=8->declField count field<>W 0.
Proof.
 intros Small Field Same;apply(f_equal U)in Same;rewrite decl_field_unsigned in Same by assumption;change(U(W 0))with 0 in Same;pose proof(U_range count);lia.
Qed.
Theorem decl_field_distinct c i f g:U c<1152921504606846976->U i<1152921504606846976->
 0<=f<8->0<=g<8->(c<>i \/f<>g)->declField c f<>declField i g.
Proof.
 intros C I F G Different Same;apply(f_equal U)in Same;rewrite !decl_field_unsigned in Same by lia.
 assert(Equal:U c=U i)by lia;apply U_injective in Equal;subst i;destruct Different;congruence||lia.
Qed.
Theorem decl_field_room m count field:U count<1152921504606846976->0<=field<8->
 U(add(declRowBase count)(W 8))<=U(len64 m(tier0 67))->bound(declField count field)(words m(tier0 67))=true.
Proof.
 intros Small Field Room;change(U(declField count 8)<=U(len64 m(tier0 67)))in Room.
 rewrite decl_field_unsigned in Room by lia;unfold bound;apply Z.ltb_lt;rewrite decl_field_unsigned by lia.
 assert(Length:U(len64 m(tier0 67))<=Z.of_nat(List.length(words m(tier0 67)))).
 { unfold len64;rewrite U_W;apply Z.mod_le;[lia|unfold wordModulus;lia]. }
 lia.
Qed.
Theorem decl_count_unsigned count:U count<1152921504606846976->U(add count(W 1))=U count+1.
Proof. intro Small;pose proof(U_range count);rewrite add_unsigned;change(U(W 1))with 1;apply Z.mod_small;unfold wordModulus;lia. Qed.
End AguaLFrontDeclPushGeometry.
Print Assumptions AguaLFrontDeclPushGeometry.decl_field_distinct.
Print Assumptions AguaLFrontDeclPushGeometry.decl_field_room.
