(** Under a nonwrapping source interval, the exact dec_chunk loop has the
    same decimal recurrence as the already verified scalar digit reader. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontReadNatScalar AguaLFrontDecChunkModel.
Import X64Words AguaL AguaLFrontReadNatScalar AguaLFrontDecChunkModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDecChunkScalar.
Local Opaque U W add decimalStep.
Theorem dec_chunk_scalar fuel m start length position acc power value resultPower:
 U start+U length<wordModulus->U position<=U length->
 decChunkModel fuel m start length position acc power=Some(value,resultPower)->
 readScalar fuel m(add start position)(add start length)acc=Some value.
Proof.
 revert position acc power value resultPower;induction fuel as[|fuel IH];intros position acc power value resultPower Fits Position Model;[discriminate|].
 cbn[decChunkModel]in Model;cbn[readScalar].
 assert(StartLength:U(add start length)=U start+U length)by(rewrite add_unsigned,Z.mod_small;[reflexivity|pose proof(U_range start);pose proof(U_range length);lia]).
 assert(StartPosition:U(add start position)=U start+U position)by(rewrite add_unsigned,Z.mod_small;[reflexivity|pose proof(U_range start);pose proof(U_range position);lia]).
 rewrite StartLength,StartPosition;destruct(U position<?U length)eqn:More.
 - apply Z.ltb_lt in More;rewrite(proj2(Z.leb_gt _ _))by lia.
   rewrite add_assoc;apply IH with(power:=mul power(W 10))(resultPower:=resultPower);try assumption.
   rewrite add_unsigned;change(U(W 1))with 1;rewrite Z.mod_small by(pose proof(U_range length);pose proof(U_range position);lia);lia.
 - apply Z.ltb_ge in More;rewrite(proj2(Z.leb_le _ _))by lia.
   injection Model as Value Power;subst value;reflexivity.
Qed.
End AguaLFrontDecChunkScalar.
Print Assumptions AguaLFrontDecChunkScalar.dec_chunk_scalar.
