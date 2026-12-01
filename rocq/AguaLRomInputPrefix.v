(** Checked ROM reads depend only on their established input prefix. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArrayMemory AguaLRomNameModel.
Import ListNotations X64Words AguaL AguaLArrayMemory AguaLRomNameModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLRomInputPrefix.
Theorem rom_getZ_append {A} (input tail:list A) index value:
 getZ input index=Some value->getZ(input++tail)index=Some value.
Proof.
 revert index;induction input as[|x xs IH];intros index Read;[discriminate|].
 cbn[getZ app]in *;destruct(Z.eqb index 0);[exact Read|].
 destruct(0<?index);[apply IH;exact Read|discriminate].
Qed.
Theorem rom_getD_append {A} (input tail:list A) default index:
 0<=index<Z.of_nat(List.length input)->getD default(input++tail)index=getD default input index.
Proof.
 intro Bound;unfold getD;assert(Index:index=Z.of_nat(Z.to_nat index))by lia.
 rewrite Index,!getZ_nat,nth_error_app1 by lia;reflexivity.
Qed.
Theorem rom_le64_append input tail index:
 0<=index->index+8<=Z.of_nat(List.length input)->le64(input++tail)index=le64 input index.
Proof.
 intros Nonnegative Bound;unfold le64;assert(Index:index=Z.of_nat(Z.to_nat index))by lia.
 rewrite Index,!skipZ_nat,skipn_app,firstn_app.
 assert(Enough:(8<=List.length(skipn(Z.to_nat index)input))%nat).
 { rewrite skipn_length;lia. }
 assert(Zero:(8-List.length(skipn(Z.to_nat index)input)=0)%nat)by lia.
 rewrite Zero;cbn[firstn];rewrite app_nil_r;reflexivity.
Qed.
Theorem rom_word_append input tail start value:
 romWord input start=Some value->romWord(input++tail)start=Some value.
Proof.
 unfold romWord;destruct(U start+8<=?Z.of_nat(List.length input))eqn:Room;[|discriminate].
 intro Read;apply Z.leb_le in Room.
 assert(Extended:(U start+8<=?Z.of_nat(List.length(input++tail)))=true).
 { apply Z.leb_le;rewrite app_length,Nat2Z.inj_add;lia. }
 rewrite Extended,rom_le64_append;[exact Read|exact(proj1(U_range start))|exact Room].
Qed.
Theorem rom_name_bytes_append input tail start count:
 U start+U count<=Z.of_nat(List.length input)->
 romNameBytes(input++tail)start count=romNameBytes input start count.
Proof.
 intro Bound;unfold romNameBytes;apply map_ext_in;intros index In.
 apply in_seq in In;rewrite rom_getD_append;[reflexivity|].
 pose proof(U_range start);pose proof(U_range count);lia.
Qed.
End AguaLRomInputPrefix.
Print Assumptions AguaLRomInputPrefix.rom_name_bytes_append.
