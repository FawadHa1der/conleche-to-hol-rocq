(** Recover the actual successful capacity check of source function 1549.
    It rules out a pool append crossing from tier 0 into tier 1. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPool
 AguaLArenaPoolAddress AguaLFrontIdGet AguaLFrontPoolRoom AguaLFrontStrPutPool
 AguaLStrLs1Pool AguaLStrLs1Execution AguaCheckerSourcePart048 AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPool
 AguaLArenaPoolAddress AguaLFrontIdGet AguaLFrontPoolRoom AguaLFrontStrPutPool
 AguaLStrLs1Pool AguaLStrLs1Execution.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLStrLs1Room.
Local Opaque U W add sub invoke poolTop poolTier poolIndex.

Theorem body_room p interpreter s signal final:
 step p interpreter(body AguaCheckerSourceFn1549)s=Ok(signal,final)->
 bound(poolIndex(poolTop(heap s)))(words(heap s)(tierA 0(poolTier(poolTop(heap s)))))=true.
Proof.
 intro Run;cbn[AguaCheckerSourceFn1549 body step evalE evalC evalCmp evalBin bind]in Run.
 destruct(ld64(heap s)(tier0 1)(W 0))as[top|error]eqn:Top;cbn[bind]in Run;[|discriminate].
 pose proof(front_id_ld64 _ _ _ _ Top)as Read;change(poolTop(heap s)=top)in Read.
 cbn[step evalE evalArgs evalC evalCmp evalBin bind setLoc locals heap Nat.eqb]in Run.
 change(W(Z.shiftr(U top)(U(W 40)mod 64)))with(poolTier top)in Run.
 change(W(Z.shiftl(U(poolTier top))(U(W 40)mod 64)))with(evalBin BShl(poolTier top)(W 40))in Run.
 rewrite source_index in Run.
 destruct(U(len64(heap s)(tierA 0(poolTier top)))<=?U(poolIndex top))eqn:Capacity;
  cbn[step evalE evalArgs evalBin bind setLoc locals heap Nat.eqb]in Run;[discriminate|].
 change(W(Z.shiftl(U(poolTier top))(U(W 40)mod 64)))with(evalBin BShl(poolTier top)(W 40))in Run.
 rewrite !source_index in Run;rewrite Read.
 destruct(bound(poolIndex top)(words(heap s)(tierA 0(poolTier top))))eqn:Room;
  [reflexivity|cbn[bind]in Run;discriminate].
Qed.

Theorem loaded fuel s value values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_ls1"[value]s=Ok(values,final)->
 PoolRoom(heap s)(poolTop(heap s))(W 1).
Proof.
 intro Run;apply invoke_body with(fd:=AguaCheckerSourceFn1549)in Run;[|exact lookup_original].
 destruct Run as(signal & last & Body & Values & Final);destruct fuel as[|k];[discriminate|].
 change(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)(body AguaCheckerSourceFn1549)
  (State(heap s)(localsInit[value]))=Ok(signal,last))in Body.
 pose proof(body_room AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)
  (State(heap s)(localsInit[value]))signal last Body)as Room.
 change(bound(poolIndex(poolTop(heap s)))(words(heap s)(tierA 0(poolTier(poolTop(heap s)))))=true)in Room.
 unfold bound in Room;apply Z.ltb_lt in Room.
 unfold PoolRoom;change(U(poolIndex(poolTop(heap s)))+1<=Z.of_nat(List.length(words(heap s)(tierA 0(poolTier(poolTop(heap s)))))));lia.
Qed.

Theorem append_tier m value:PoolOK m->PoolRoom m(poolTop m)(W 1)->
 poolTop(pushed m value)=add(poolTop m)(W 1)->
 U(poolTop(pushed m value))<1099511627776 \/1099511627776<=U(poolTop m).
Proof.
 intros Pool Room Top;pose proof(pool_room_small m(poolTop m)(W 1)(pool_ok_small m Pool)Room)as Capacity.
 destruct(Z_lt_ge_dec(U(poolTop m))1099511627776)as[Low|High];[left|right;exact High].
 assert(Index:U(poolIndex(poolTop m))=U(poolTop m)).
 { rewrite pool_index_unsigned;apply Z.mod_small;pose proof(U_range(poolTop m));lia. }
 rewrite Top,pool_slice_add_unsigned by exact Capacity;rewrite Index in Capacity;exact Capacity.
Qed.
End AguaLStrLs1Room.
Print Assumptions AguaLStrLs1Room.loaded.
Print Assumptions AguaLStrLs1Room.append_tier.
