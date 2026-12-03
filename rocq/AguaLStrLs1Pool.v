(** The concrete one-word pool append in upstream str_ls1. This proves
    its pool invariant, new word and old-slice preservation before intern_ls;
    it does not assume preservation by the later interning call. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory
 AguaLArenaWriteRecord AguaLArenaWriteRecordValue AguaLArenaPool AguaLArenaPoolAddress
 AguaLArenaPoolPrefix AguaLArenaGrowthFrame AguaLFrontPoolPrefixFrame AguaLFrontPoolRoom
 AguaLFrontStrPutPool AguaLFrontStringWriteFrame AguaLFrontPoolFinish
 AguaLFrontUtf8Model AguaLFrontUtf8PoolCursor.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaWriteRecord
 AguaLArenaWriteRecordValue AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPoolPrefix
 AguaLArenaGrowthFrame AguaLFrontPoolPrefixFrame AguaLFrontPoolRoom AguaLFrontStrPutPool
 AguaLFrontStringWriteFrame AguaLFrontPoolFinish AguaLFrontUtf8Model AguaLFrontUtf8PoolCursor.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLStrLs1Pool.
Definition pushed m value:=set64(poolStore m(poolTop m)value)(tier0 1)(W 0)(add(poolTop m)(W 1)).
Local Opaque U W add sub poolTop poolTier poolIndex.

Lemma source_index top:sub top(evalBin BShl(poolTier top)(W 40))=poolIndex top.
Proof.
 apply U_injective;change(U(sub top(AguaLFrontUtf8ReadResult.AguaLFrontUtf8ReadResult.utf8Base top))=U(poolIndex top)).
 rewrite sub_unsigned,utf8_pool_base.
 replace(U top-(U top-U(poolIndex top)))with(U(poolIndex top))by lia.
 apply Z.mod_small;apply U_range.
Qed.

Lemma frame m value:StringWriteFrame m(pushed m value).
Proof.
 unfold pushed,poolStore;constructor.
 - intros;reflexivity.
 - intros;reflexivity.
 - intro a;rewrite !AguaLBceState.AguaLBceState.size_set64;reflexivity.
 - intros a Pool Ctl;rewrite words_set64_other by exact Ctl.
   apply words_set64_other;intro Same;apply(f_equal arr)in Same;apply Pool;exact Same.
 - intros i Different;rewrite read_word_set64_index by congruence.
   apply read_word_set64_other;intro Same;apply(f_equal arr)in Same;discriminate.
Qed.

Lemma prefix m value:PoolOK m->PoolPrefixAgree m(pushed m value)(poolTop m).
Proof.
 intro OK;assert(Old:PoolPrefixAgree m(poolStore m(poolTop m)value)(poolTop m)).
 { apply pool_prefix_from_tier;[apply pool_ok_top;exact OK|apply growth_frame_store|].
   intros x Before;apply read_word_set64_index;intro Same;rewrite Same in Before;lia. }
 intros address Before;unfold pushed;rewrite pool_read_control;exact(Old address Before).
Qed.

Theorem append m value:PoolOK m->
 bound(poolIndex(poolTop m))(words m(tierA 0(poolTier(poolTop m))))=true->
 PoolOK(pushed m value) /\ PoolPrefixAgree m(pushed m value)(poolTop m) /\
 poolRead(pushed m value)(poolTop m)=value /\ poolTop(pushed m value)=add(poolTop m)(W 1).
Proof.
 intros OK Room.
 assert(Frontier:poolTop(pushed m value)=add(poolTop m)(W 1)).
 { change(readWord(pushed m value)(tier0 1)(W 0)=add(poolTop m)(W 1)).
   unfold pushed;apply read_word_here;unfold bound,poolStore;rewrite AguaLBceState.AguaLBceState.size_set64.
   apply Z.ltb_lt;change(0<Z.of_nat(List.length(words m(tier0 1))));exact(proj1 OK). }
 assert(NextRoom:PoolRoom m(poolTop m)(W 1)).
 { unfold PoolRoom;change(U(poolIndex(poolTop m))+1<=Z.of_nat(List.length(words m(tierA 0(poolTier(poolTop m)))))).
   unfold bound in Room;apply Z.ltb_lt in Room;lia. }
 split.
 - exact(pool_ok_append m(pushed m value)(W 1)OK(frame m value)Frontier NextRoom).
 - split;[apply prefix;exact OK|split;[|exact Frontier]].
   unfold pushed;rewrite pool_read_control;unfold poolRead,poolStore;apply read_word_here;exact Room.
Qed.
End AguaLStrLs1Pool.
Print Assumptions AguaLStrLs1Pool.append.
