(** Actual capacity and product-length guards imply mathematical two-word
    append room. No implicit no-overflow hypothesis is imposed. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLCapacityWords AguaLArenaSchema AguaLArenaSchemas AguaLArenaAppendContracts
 AguaLArenaTripleExprLayout AguaLArenaTripleFindCode.
Import X64Words AguaL AguaLArenaMemory AguaLCapacityWords AguaLArenaSchema AguaLArenaSchemas AguaLArenaAppendContracts
 AguaLArenaTripleExprLayout AguaLArenaTripleFindCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTriplePushRoom.
Local Opaque U W.
Theorem triple_push_room kind m t:
 U(count(constructorSchema(tripleExprConstructor kind))m t)<67108864->
 U(mul(add(count(constructorSchema(tripleExprConstructor kind))m t)(W 1))(W 2))<=U(len64 m(tierA(tripleRecordArray kind)t))->
 PushRoom(constructorSchema(tripleExprConstructor kind))m t.
Proof.
 intros Cap Room;set(c:=count(constructorSchema(tripleExprConstructor kind))m t)in *.
 assert(One:U(W 1)=1)by reflexivity.
 assert(Increment:U(add c(W 1))=U c+1).
 { rewrite add_unsigned,One,Z.mod_small;[reflexivity|pose proof(U_range c);unfold wordModulus;lia]. }
 assert(Product:U(mul(add c(W 1))(W 2))=2*(U c+1)).
 { rewrite mul_unsigned,Increment;change(((U c+1)*2)mod wordModulus=2*(U c+1));rewrite Z.mod_small;[ring|pose proof(U_range c);unfold wordModulus;lia]. }
 rewrite Product in Room;pose proof(observed_length_le(tierA(tripleRecordArray kind)t)m)as Length.
 unfold PushRoom;fold c;split.
 - destruct kind;exact Cap.
 - assert(Width:U(recordWidth(constructorSchema(tripleExprConstructor kind)))=2)by(destruct kind;reflexivity).
   rewrite Width;change(2*(U c+1)<=Z.of_nat(List.length(words m(tierA(tripleRecordArray kind)t))));lia.
Qed.
End AguaLArenaTriplePushRoom.
Print Assumptions AguaLArenaTriplePushRoom.triple_push_room.
