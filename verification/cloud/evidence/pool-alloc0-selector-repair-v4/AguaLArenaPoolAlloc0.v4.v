(** Source-only draft: exact successful pool_alloc0/Fn1312 execution.
    Capacity and the actual header-store bound are extracted from success.
    In scratch mode the resulting single PT0[0] write yields PoolGrow0 and
    preserves old live slices. No payload is copied here: pool_copy0's
    embedded While, copied-query validity, promotion and reset remain open. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceState
 AguaLArenaMemory AguaLArenaSlots AguaLArenaWriteRecord AguaLArenaWriteRecordValue
 AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPoolPrefix
 AguaLArenaNameStringSlices AguaLArenaPoolGrow0 AguaLFrontStrPutPool
 AguaLFrontIdGet AguaCheckerSourcePart041.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceState
 AguaLArenaMemory AguaLArenaSlots AguaLArenaWriteRecord AguaLArenaWriteRecordValue
 AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPoolPrefix
 AguaLArenaNameStringSlices AguaLArenaPoolGrow0 AguaLFrontStrPutPool AguaLFrontIdGet.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPoolAlloc0.

Definition poolAlloc0Body :=
 Seq(Assign 1(Ld64 1(Const(W 0))))
 (Seq(Ite(Compare Eq(Binary BShr(Var 1)(Const(W 40)))(Const(W 0)))
   (Assign 2(Var 1))(Assign 2(Ld64 62(Const(W 0)))))
 (Seq(Ite(Compare Ult(Len64T 0(Const(W 0)))(Var 2))(Stop(Const(W 0)))Skip)
 (Seq(Ite(Compare Ult(Binary BSub(Len64T 0(Const(W 0)))(Var 2))(Var 0))
   (Stop(Const(W 0)))Skip)
 (Seq(Ite(Compare Eq(Binary BShr(Var 1)(Const(W 40)))(Const(W 0)))
   (St64 1(Const(W 0))(Binary BAdd(Var 2)(Var 0)))
   (St64 62(Const(W 0))(Binary BAdd(Var 2)(Var 0))))
 (Return[Var 2]))))).
Definition exactPoolAlloc0 := FunDecl 1 3 poolAlloc0Body.
Theorem pool_alloc0_literal : exactPoolAlloc0=AguaCheckerSourceFn1312.
Proof. reflexivity. Qed.

Definition alloc0Low top := eqb(poolTier top)(W 0).
Definition alloc0Q m := if alloc0Low(poolTop m) then poolTop m else poolSavedTop m.
Definition alloc0Header m := if alloc0Low(poolTop m) then tier0 1 else tier0 62.
Definition alloc0Mem m length := set64 m(alloc0Header m)(W 0)(add(alloc0Q m)length).
Record PoolAlloc0Facts m length returned final : Prop := {
 alloc0_returned : returned=[alloc0Q m];
 alloc0_ctl_read : ld64 m(tier0 1)(W 0)=Ok(poolTop m);
 alloc0_saved_read : alloc0Low(poolTop m)=false ->
   ld64 m(tier0 62)(W 0)=Ok(poolSavedTop m);
 alloc0_start_guard : U(alloc0Q m)<=U(len64 m(tier0 0));
 alloc0_length_guard : U length<=U(sub(len64 m(tier0 0))(alloc0Q m));
 alloc0_store_bound : bound(W 0)(words m(alloc0Header m))=true;
 alloc0_memory : final=alloc0Mem m length
}.
Local Opaque word byte U W add sub len64 ld64 set64 bound poolTier.

(** All fuel values and both allocation branches; no PoolOK, capacity,
    supplied final memory, or assumed successful callee contract. *)
Theorem pool_alloc0_success p fuel name s length returned final :
 lookup p name=Some exactPoolAlloc0 ->
 invoke p(exec p fuel)name[length]s=Ok(returned,final) ->
 locals final=locals s /\ PoolAlloc0Facts(heap s)length returned(heap final).
Proof.
 intros Lookup Run;destruct fuel as[|fuel];
 [unfold invoke in Run;rewrite Lookup in Run;discriminate|].
 unfold invoke in Run;rewrite Lookup in Run.
 cbn[exactPoolAlloc0 body exec poolAlloc0Body step evalC evalE evalCmp evalArgs bind
   locals localsInit nth heap setLoc setHeap Nat.eqb]in Run.
 destruct(ld64(heap s)(tier0 1)(W 0))as[top|error]eqn:Top;
 cbn[bind setLoc locals heap localsInit nth Nat.eqb]in Run;[|discriminate].
 pose proof(front_id_ld64(heap s)(tier0 1)(W 0)top Top)as TopValue.
 change(poolTop(heap s)=top)in TopValue;subst top.
 change(evalBin BShr(poolTop(heap s))(W 40))with(poolTier(poolTop(heap s)))in Run.
 change(eqb(poolTier(poolTop(heap s)))(W 0))with(alloc0Low(poolTop(heap s)))in Run.
 change(tierA 0(W 0))with(tier0 0)in Run.
 destruct(alloc0Low(poolTop(heap s)))eqn:Low;
 cbn[bind setLoc locals heap localsInit nth Nat.eqb]in Run.
 - destruct(U(len64(heap s)(tier0 0))<?U(poolTop(heap s)))eqn:Start;
   cbn[bind setLoc locals heap localsInit nth Nat.eqb]in Run;[discriminate|].
   change(evalBin BSub(len64(heap s)(tier0 0))(poolTop(heap s)))
     with(sub(len64(heap s)(tier0 0))(poolTop(heap s)))in Run.
   destruct(U(sub(len64(heap s)(tier0 0))(poolTop(heap s)))<?U length)eqn:Room;
   cbn[bind setLoc locals heap localsInit nth Nat.eqb]in Run;[discriminate|].
   change(evalBin BShr(poolTop(heap s))(W 40))with(poolTier(poolTop(heap s)))in Run.
   change(eqb(poolTier(poolTop(heap s)))(W 0))with(alloc0Low(poolTop(heap s)))in Run.
   rewrite Low in Run;cbn[bind]in Run.
   change(evalBin BAdd(poolTop(heap s))length)with(add(poolTop(heap s))length)in Run.
   destruct(bound(W 0)(words(heap s)(tier0 1)))eqn:Store;
   cbn[bind setHeap setLoc locals heap localsInit nth Nat.eqb retVal]in Run;[|discriminate].
   injection Run as Returned Final;subst returned final;split;[reflexivity|constructor].
   + unfold alloc0Q;rewrite Low;reflexivity.
   + exact Top.
   + intro Other;rewrite Low in Other;discriminate.
   + unfold alloc0Q;rewrite Low;apply Z.ltb_ge;exact Start.
   + unfold alloc0Q;rewrite Low;apply Z.ltb_ge;exact Room.
   + unfold alloc0Header;rewrite Low;exact Store.
   + unfold alloc0Mem,alloc0Header,alloc0Q;rewrite Low;reflexivity.
 - destruct(ld64(heap s)(tier0 62)(W 0))as[saved|error]eqn:Saved;
   cbn[bind setLoc locals heap localsInit nth Nat.eqb]in Run;[|discriminate].
   pose proof(front_id_ld64(heap s)(tier0 62)(W 0)saved Saved)as SavedValue.
   change(poolSavedTop(heap s)=saved)in SavedValue;subst saved.
   destruct(U(len64(heap s)(tier0 0))<?U(poolSavedTop(heap s)))eqn:Start;
   cbn[bind setLoc locals heap localsInit nth Nat.eqb]in Run;[discriminate|].
   change(evalBin BSub(len64(heap s)(tier0 0))(poolSavedTop(heap s)))
     with(sub(len64(heap s)(tier0 0))(poolSavedTop(heap s)))in Run.
   destruct(U(sub(len64(heap s)(tier0 0))(poolSavedTop(heap s)))<?U length)eqn:Room;
   cbn[bind setLoc locals heap localsInit nth Nat.eqb]in Run;[discriminate|].
   change(evalBin BShr(poolTop(heap s))(W 40))with(poolTier(poolTop(heap s)))in Run.
   change(eqb(poolTier(poolTop(heap s)))(W 0))with(alloc0Low(poolTop(heap s)))in Run.
   rewrite Low in Run;cbn[bind]in Run.
   change(evalBin BAdd(poolSavedTop(heap s))length)with(add(poolSavedTop(heap s))length)in Run.
   destruct(bound(W 0)(words(heap s)(tier0 62)))eqn:Store;
   cbn[bind setHeap setLoc locals heap localsInit nth Nat.eqb retVal]in Run;[|discriminate].
   injection Run as Returned Final;subst returned final;split;[reflexivity|constructor].
   + unfold alloc0Q;rewrite Low;reflexivity.
   + exact Top.
   + intro Other;exact Saved.
   + unfold alloc0Q;rewrite Low;apply Z.ltb_ge;exact Start.
   + unfold alloc0Q;rewrite Low;apply Z.ltb_ge;exact Room.
   + unfold alloc0Header;rewrite Low;exact Store.
   + unfold alloc0Mem,alloc0Header,alloc0Q;rewrite Low;reflexivity.
Qed.

(** The actual two guards imply an unwrapped persistent interval. The only
    size assumption is the existing physical PoolSmall invariant. *)
Local Transparent len64 set64.
Theorem pool_alloc0_geometry m length returned final :
 PoolSmall m -> PoolAlloc0Facts m length returned final ->
 U(alloc0Q m)+U length<=Z.of_nat(List.length(words m(tier0 0))) /\
 U(add(alloc0Q m)length)=U(alloc0Q m)+U length /\
 U(alloc0Q m)<1099511627776 /\ U(add(alloc0Q m)length)<1099511627776.
Proof.
 intros[Small High]Facts.
 pose proof(alloc0_start_guard _ _ _ _ Facts)as Start.
 pose proof(alloc0_length_guard _ _ _ _ Facts)as Room.
 assert(Size:U(len64 m(tier0 0))=Z.of_nat(List.length(words m(tier0 0)))).
 { unfold len64;rewrite U_W;apply Z.mod_small;unfold wordModulus;lia. }
 rewrite Size in Start.
 assert(Remaining:U(sub(len64 m(tier0 0))(alloc0Q m))=
   Z.of_nat(List.length(words m(tier0 0)))-U(alloc0Q m)).
 { rewrite sub_unsigned,Size;apply Z.mod_small;pose proof(U_range(alloc0Q m));
   unfold wordModulus;lia. }
 rewrite Remaining in Room.
 assert(Unsigned:U(add(alloc0Q m)length)=U(alloc0Q m)+U length).
 { rewrite add_unsigned;apply Z.mod_small;pose proof(U_range(alloc0Q m));
   pose proof(U_range length);unfold wordModulus;lia. }
 repeat split;try exact Unsigned;rewrite ?Unsigned;pose proof(U_range length);lia.
Qed.

Lemma alloc0_scratch_branch m : PoolOK m ->
 1099511627776<=U(poolTop m) -> alloc0Low(poolTop m)=false.
Proof.
 intros Pool Scratch;pose proof(pool_ok_top m Pool)as Top.
 unfold alloc0Low;rewrite(pool_tier_high(poolTop m)ltac:(lia)).
 unfold eqb;rewrite one_unsigned,zero_unsigned;reflexivity.
Qed.

(** The saved-tier allocation writes only PT0[0]; it does not fill the newly
    allocated cells. Grow0/SlKeep therefore concern old observations only. *)
Theorem pool_alloc0_scratch_growth m length returned final :
 PoolOK m -> 1099511627776<=U(poolTop m) ->
 PoolAlloc0Facts m length returned final ->
 returned=[poolSavedTop m] /\
 final=set64 m(tier0 62)(W 0)(add(poolSavedTop m)length) /\
 U(poolSavedTop final)=U(poolSavedTop m)+U length /\
 bytes final=bytes m /\ globals final=globals m /\
 PoolGrow0 m final /\ PoolSlKeep m final /\ PoolOK final /\
 RecordSliceLive final(W 0)(poolSavedTop m)length.
Proof.
 intros Pool Scratch Facts.
 pose proof(alloc0_scratch_branch m Pool Scratch)as Low.
 assert(Point:alloc0Q m=poolSavedTop m)by(unfold alloc0Q;rewrite Low;reflexivity).
 pose proof(alloc0_memory _ _ _ _ Facts)as Memory.
 unfold alloc0Mem,alloc0Header in Memory;rewrite Low,Point in Memory.
 pose proof(alloc0_store_bound _ _ _ _ Facts)as Store.
 unfold alloc0Header in Store;rewrite Low in Store.
 destruct(pool_alloc0_geometry m length returned final(pool_ok_small m Pool)Facts)
   as[Capacity[Unsigned[Persistent Ending]]].
 rewrite Point in Capacity,Unsigned,Persistent,Ending.
 assert(Saved:poolSavedTop final=add(poolSavedTop m)length).
 { rewrite Memory;unfold poolSavedTop at 1;apply read_word_here;exact Store. }
 assert(Growth:PoolGrow0 m final).
 { constructor.
   - constructor.
     + intros a NotPool NotSaved NotCtl;rewrite Memory;apply words_set64_other;exact NotSaved.
     + intro i;rewrite Memory;apply read_word_set64_other;discriminate.
     + intro a;rewrite Memory;apply size_set64.
   - intros k Before;rewrite Memory,words_set64_other by discriminate;reflexivity.
   - rewrite Saved,Unsigned;pose proof(U_range length);lia.
   - rewrite Saved,Unsigned,Memory,size_set64;exact Capacity.
   - exact Scratch. }
 assert(Slice:RecordSliceLive final(W 0)(poolSavedTop m)length).
 { split;[split|intro Zero;exact Persistent].
   - rewrite(grow0_top m final Growth);pose proof(proj1(pool_ok_small m Pool));lia.
   - right;right;rewrite Saved,Unsigned;lia. }
 split;[rewrite <-Point;exact(alloc0_returned _ _ _ _ Facts)|].
 split;[exact Memory|split;[rewrite Saved;exact Unsigned|]].
 split;[rewrite Memory;reflexivity|split;[rewrite Memory;reflexivity|]].
 split;[exact Growth|split;[exact(grow0_slkeep m final Pool Growth)|]].
 split;[exact(grow0_pool_ok m final Pool Growth)|exact Slice].
Qed.

(** Literal program-entry wrapper. Neither final heap, final capacity,
    saved-header bounds, nor pool growth is a premise. *)
Theorem pool_alloc0_literal_scratch p fuel s length returned final :
 lookup p "pool_alloc0"=Some AguaCheckerSourceFn1312 ->
 PoolOK(heap s) -> 1099511627776<=U(poolTop(heap s)) ->
 invoke p(exec p fuel)"pool_alloc0"[length]s=Ok(returned,final) ->
 locals final=locals s /\ returned=[poolSavedTop(heap s)] /\
 heap final=set64(heap s)(tier0 62)(W 0)(add(poolSavedTop(heap s))length) /\
 U(poolSavedTop(heap final))=U(poolSavedTop(heap s))+U length /\
 bytes(heap final)=bytes(heap s) /\ globals(heap final)=globals(heap s) /\
 PoolGrow0(heap s)(heap final) /\ PoolSlKeep(heap s)(heap final) /\ PoolOK(heap final) /\
 RecordSliceLive(heap final)(W 0)(poolSavedTop(heap s))length.
Proof.
 intros Lookup Pool Scratch Run;rewrite <-pool_alloc0_literal in Lookup.
 destruct(pool_alloc0_success p fuel "pool_alloc0" s length returned final Lookup Run)as[Locals Facts].
 split;[exact Locals|exact(pool_alloc0_scratch_growth(heap s)length returned(heap final)Pool Scratch Facts)].
Qed.

End AguaLArenaPoolAlloc0.
Print Assumptions AguaLArenaPoolAlloc0.pool_alloc0_success.
Print Assumptions AguaLArenaPoolAlloc0.pool_alloc0_geometry.
Print Assumptions AguaLArenaPoolAlloc0.pool_alloc0_literal_scratch.
