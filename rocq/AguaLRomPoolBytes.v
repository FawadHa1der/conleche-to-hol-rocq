(** Each byte copied by the actual ROM writer is recovered through the
    tagged pool reader and the existing finite name-component decoder. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAddress AguaLArenaHandleBitOps
 AguaLArenaNamePoolBytes AguaLFrontPoolRoom AguaLFrontStrPutPool AguaLFrontCopyReadValue AguaLFrontPoolPrefixFrame AguaLRomPoolMemory.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAddress AguaLArenaHandleBitOps
 AguaLArenaNamePoolBytes AguaLFrontPoolRoom AguaLFrontStrPutPool AguaLFrontCopyReadValue AguaLFrontPoolPrefixFrame AguaLRomPoolMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLRomPoolBytes.
Local Opaque U W add sub poolTier poolIndex.
Theorem rom_pool_byte m source start count index:
 PoolOK m->PoolRoom m(poolTop m)count->U start+U count<wordModulus->
 (index<Z.to_nat(U count))%nat->
 poolRead(romPoolMemory m source start count)(add(poolTop m)(W(Z.of_nat index)))=
 W(UB(getD(B 0)source(U start+Z.of_nat index))).
Proof.
 intros Pool Room Input Within.
 pose proof(pool_room_small m(poolTop m)count(pool_ok_small m Pool)Room)as Fit.
 assert(Index:0<=Z.of_nat index<U count)by(apply Nat2Z.inj_lt in Within;rewrite Z2Nat.id in Within by exact(proj1(U_range count));lia).
 assert(Word:U(W(Z.of_nat index))=Z.of_nat index)by(apply word_constant_value;pose proof(U_range count);lia).
 unfold romPoolMemory;rewrite pool_read_control,pool_read_resolved by(rewrite Word;lia).
 assert(Destination:U(add(poolIndex(poolTop m))(W(Z.of_nat index)))=U(poolIndex(poolTop m))+Z.of_nat index).
 { rewrite add_unsigned,Word;apply Z.mod_small;pose proof(pool_index_bound(poolTop m));unfold wordModulus;lia. }
 unfold romPoolCopy;rewrite copy8w_read_value.
 - rewrite Destination;replace(U start+(U(poolIndex(poolTop m))+Z.of_nat index)-U(poolIndex(poolTop m)))with(U start+Z.of_nat index)by ring;reflexivity.
 - rewrite Z2Nat.id by exact(proj1(U_range count));unfold wordModulus;lia.
 - rewrite Z2Nat.id by exact(proj1(U_range count));exact Input.
 - rewrite Z2Nat.id by exact(proj1(U_range count));exact Room.
 - rewrite Destination,Z2Nat.id by exact(proj1(U_range count));lia.
Qed.
Theorem rom_pool_name_bytes m source start count:
 PoolOK m->PoolRoom m(poolTop m)count->U start+U count<wordModulus->
 namePoolBytes(romPoolMemory m source start count)(poolTop m)count=
 List.map(fun index=>Z.to_nat(UB(getD(B 0)source(U start+Z.of_nat index))))(seq 0(Z.to_nat(U count))).
Proof.
 intros Pool Room Input;unfold namePoolBytes;apply map_ext_in;intros index Within;apply in_seq in Within.
 rewrite rom_pool_byte by(first[exact Pool|exact Room|exact Input|lia]).
 rewrite U_W,Z.mod_small;[reflexivity|pose proof(UB_range(getD(B 0)source(U start+Z.of_nat index)));unfold wordModulus;lia].
Qed.
End AguaLRomPoolBytes.
Print Assumptions AguaLRomPoolBytes.rom_pool_name_bytes.
