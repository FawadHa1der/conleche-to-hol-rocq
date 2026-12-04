(** Saved-persistent-pool growth from pinned Arena/PromoteCopy.lean.
    PoolGrow0 is the five-field Grow0, with its MemFrame expanded into
    concrete array/control/size equations.  It does not assume preservation
    of a store relation or of any denotation.  PoolSlKeep retains all three
    upstream SlKeep clauses, including optional virtual-pool observations.

    poolVirtualAt models the fixed 2^41-cell vpool: an in-range cell is
    Some of a defaulted physical read, even if the backing array is shorter.
    It is NOT nth_error of a backing physical array.  No actual pool_copy0
    execution, interner, temporary flag change or scratch reset is claimed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSlots AguaLArenaPool
 AguaLArenaPoolAddress AguaLArenaPoolPrefix AguaLArenaPoolReadback
 AguaLArenaNamePoolBytes AguaLArenaHandleBitOps AguaLCoreGrowth
 AguaLArenaNameStringSlices AguaLFrontStrPutPool.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSlots AguaLArenaPool
 AguaLArenaPoolAddress AguaLArenaPoolPrefix AguaLArenaPoolReadback
 AguaLArenaNamePoolBytes AguaLArenaHandleBitOps AguaLCoreGrowth
 AguaLArenaNameStringSlices AguaLFrontStrPutPool.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPoolGrow0.

(** Exactly MemFrame [POOL, PT0] [] on the word-array memory.  As in the
    upstream MemFrame, byte arrays and globals are not fields of this record;
    actual-operation byte/global frames must be proved separately. *)
Record PoolCopyFrame (m final:mem) : Prop := {
 copy_frame_arrays:forall a,a<>tier0 0 -> a<>tier0 62 -> a<>tier0 1 ->
   words final a=words m a;
 copy_frame_controls:forall i,readWord final(tier0 1)i=readWord m(tier0 1)i;
 copy_frame_sizes:forall a,List.length(words final a)=List.length(words m a)
}.
Record PoolGrow0 (m final:mem) : Prop := {
 grow0_frame:PoolCopyFrame m final;
 grow0_low:forall k,(k<Z.to_nat(U(poolSavedTop m)))%nat ->
   nth_error(words final(tier0 0))k=nth_error(words m(tier0 0))k;
 grow0_saved_le:U(poolSavedTop m)<=U(poolSavedTop final);
 grow0_saved_cap:U(poolSavedTop final)<=Z.of_nat(List.length(words final(tier0 0)));
 grow0_scratch_top:1099511627776<=U(poolTop m)
}.
Definition poolVirtualAt m (i:nat) : option word :=
 if Z.of_nat i<?2199023255552 then Some(poolRead m(W(Z.of_nat i))) else None.
Definition poolVirtualRead m i := match poolVirtualAt m i with
 | Some value=>value | None=>W 0 end.
Record PoolSlKeep (m final:mem) : Prop := {
 slkeep_top:poolTop final=poolTop m;
 slkeep_above:forall x,U(poolTop m)<=Z.of_nat x -> Z.of_nat x<2199023255552 ->
   (Z.of_nat x<1099511627776 <-> U(poolTop m)<1099511627776) ->
   poolVirtualAt final x=poolVirtualAt m x;
 slkeep_live:forall o l,PoolSliceLive m o l -> PoolSliceLive final o l /\
   forall k,(k<Z.to_nat(U l))%nat ->
    poolVirtualRead final(Z.to_nat(U o)+k)=poolVirtualRead m(Z.to_nat(U o)+k)
}.
Local Opaque word byte U W add poolTier poolIndex.

Theorem copy_frame_refl m : PoolCopyFrame m m.
Proof. constructor;intros;reflexivity. Qed.
Theorem copy_frame_trans m middle final :
 PoolCopyFrame m middle -> PoolCopyFrame middle final -> PoolCopyFrame m final.
Proof.
 intros A B;constructor.
 - intros a Pool Saved Ctl;rewrite(copy_frame_arrays _ _ B a Pool Saved Ctl).
   exact(copy_frame_arrays _ _ A a Pool Saved Ctl).
 - intro i;rewrite(copy_frame_controls _ _ B i);exact(copy_frame_controls _ _ A i).
 - intro a;rewrite(copy_frame_sizes _ _ B a);exact(copy_frame_sizes _ _ A a).
Qed.
Theorem grow0_top m final : PoolGrow0 m final -> poolTop final=poolTop m.
Proof. intro Growth;exact(copy_frame_controls _ _(grow0_frame _ _ Growth)(W 0)). Qed.
Theorem grow0_flag m final : PoolGrow0 m final -> scratchFlag final=scratchFlag m.
Proof. intro Growth;exact(copy_frame_controls _ _(grow0_frame _ _ Growth)(W 1)). Qed.
Theorem grow0_capacity m final : PoolGrow0 m final -> poolCapacity final=poolCapacity m.
Proof.
 intro Growth;unfold poolCapacity;rewrite !(copy_frame_sizes _ _(grow0_frame _ _ Growth));reflexivity.
Qed.
Theorem grow0_high_array m final : PoolGrow0 m final ->
 words final(Tiered 0 true)=words m(Tiered 0 true).
Proof.
 intro Growth;apply(copy_frame_arrays _ _(grow0_frame _ _ Growth));discriminate.
Qed.

Theorem pool_tier_low a : U a<1099511627776 -> poolTier a=W 0.
Proof.
 intro Low;apply U_injective;rewrite pool_tier_unsigned,zero_unsigned.
 apply Z.div_small;pose proof(U_range a);lia.
Qed.
Theorem pool_tier_high a : 1099511627776<=U a<2199023255552 -> poolTier a=W 1.
Proof.
 intro High;apply U_injective;rewrite pool_tier_unsigned,one_unsigned.
 symmetry;apply Z.div_unique with(r:=U a-1099511627776);[left;lia|lia].
Qed.
Theorem grow0_pool_read m final a : PoolOK m -> PoolGrow0 m final ->
 U a<U(poolTop m) -> (U a<1099511627776 -> U a<U(poolSavedTop m)) ->
 poolRead final a=poolRead m a.
Proof.
 intros Pool Growth Below Saved;pose proof(pool_ok_top m Pool)as Top.
 destruct(Z_lt_ge_dec(U a)1099511627776)as[Low|High].
 - unfold poolRead;rewrite(pool_tier_low a Low).
   change(readWord final(tier0 0)(poolIndex a)=readWord m(tier0 0)(poolIndex a)).
   rewrite !read_word_nat;unfold readAt.
   rewrite(grow0_low _ _ Growth(Z.to_nat(U(poolIndex a))));[reflexivity|].
   rewrite pool_index_unsigned,Z.mod_small by(pose proof(U_range a);lia).
   pose proof(U_range a);pose proof(U_range(poolSavedTop m));specialize(Saved Low);lia.
 - unfold poolRead;rewrite(pool_tier_high a ltac:(lia)).
   change(readWord final(Tiered 0 true)(poolIndex a)=readWord m(Tiered 0 true)(poolIndex a)).
   unfold readWord;rewrite(grow0_high_array m final Growth);reflexivity.
Qed.

Theorem grow0_slice m final o l : PoolGrow0 m final ->
 PoolSliceLive m o l -> PoolSliceLive final o l.
Proof.
 intros Growth[Bound Life];unfold PoolSliceLive;rewrite(grow0_top _ _ Growth).
 pose proof(grow0_saved_le _ _ Growth);split;[exact Bound|].
 destruct Life as[Low|[High|Saved]];[left;exact Low|right;left;exact High|right;right;lia].
Qed.
Theorem grow0_record_slice m final t o l : PoolGrow0 m final ->
 RecordSliceLive m t o l -> RecordSliceLive final t o l.
Proof.
 intros Growth[Live Persistent];split;[exact(grow0_slice m final o l Growth Live)|exact Persistent].
Qed.
Theorem grow0_live_read m final o l k : PoolOK m -> PoolGrow0 m final ->
 PoolSliceLive m o l -> (k<Z.to_nat(U l))%nat ->
 poolRead final(add o(W(Z.of_nat k)))=poolRead m(add o(W(Z.of_nat k))).
Proof.
 intros Pool Growth[Bound Life]Inside.
 assert(K:0<=Z.of_nat k<U l)by(pose proof(U_range l);lia).
 assert(Kword:U(W(Z.of_nat k))=Z.of_nat k).
 { apply word_constant_value;pose proof(U_range l);lia. }
 assert(Address:U(add o(W(Z.of_nat k)))=U o+Z.of_nat k).
 { rewrite add_unsigned,Kword;apply Z.mod_small;pose proof(U_range o);pose proof(U_range(poolTop m));lia. }
 apply(grow0_pool_read m final _ Pool Growth);rewrite Address.
 - lia.
 - intro Low;pose proof(grow0_scratch_top _ _ Growth).
   destruct Life as[Before|[High|Saved]];lia.
Qed.
Theorem grow0_live_words m final o l : PoolOK m -> PoolGrow0 m final ->
 PoolSliceLive m o l -> poolWords final o l=poolWords m o l.
Proof.
 intros Pool Growth Live;unfold poolWords.
 change(W 0)with(W(Z.of_nat 0));rewrite !pool_words_sequence.
 apply map_ext_in;intros k Inside;apply in_seq in Inside.
 exact(grow0_live_read m final o l k Pool Growth Live ltac:(lia)).
Qed.
Theorem grow0_live_bytes m final o l : PoolOK m -> PoolGrow0 m final ->
 PoolSliceLive m o l -> namePoolBytes final o l=namePoolBytes m o l.
Proof.
 intros Pool Growth Live;rewrite !name_pool_bytes_words,(grow0_live_words m final o l Pool Growth Live);reflexivity.
Qed.
Theorem grow0_pool_ok m final : PoolOK m -> PoolGrow0 m final -> PoolOK final.
Proof.
 intros[Ctl[Cap[Top[Saved Inside]]]]Growth.
 unfold PoolOK;rewrite(grow0_capacity m final Growth),(grow0_top m final Growth).
 rewrite !(copy_frame_sizes _ _(grow0_frame _ _ Growth)).
 split;[exact Ctl|split;[exact Cap|split;[exact Top|split;[|exact Inside]]]].
 right;pose proof(grow0_saved_cap _ _ Growth)as Fit.
 rewrite(copy_frame_sizes _ _(grow0_frame _ _ Growth))in Fit;exact Fit.
Qed.

Theorem pool_virtual_at_inside m i : Z.of_nat i<2199023255552 ->
 poolVirtualAt m i=Some(poolRead m(W(Z.of_nat i))).
Proof. intro Inside;unfold poolVirtualAt;rewrite(proj2(Z.ltb_lt _ _)Inside);reflexivity. Qed.
Theorem pool_virtual_read_inside m i : Z.of_nat i<2199023255552 ->
 poolVirtualRead m i=poolRead m(W(Z.of_nat i)).
Proof. intro Inside;unfold poolVirtualRead;rewrite(pool_virtual_at_inside m i Inside);reflexivity. Qed.
Theorem pool_virtual_read_address m o k : U o+Z.of_nat k<2199023255552 ->
 poolVirtualRead m(Z.to_nat(U o)+k)=poolRead m(add o(W(Z.of_nat k))).
Proof.
 intro Bound;pose proof(U_range o)as O.
 rewrite pool_virtual_read_inside by(rewrite Nat2Z.inj_add,Z2Nat.id by lia;lia).
 rewrite Nat2Z.inj_add,Z2Nat.id by lia;f_equal;apply U_injective.
 assert(K:U(W(Z.of_nat k))=Z.of_nat k).
 { apply word_constant_value;unfold wordModulus;lia. }
 rewrite U_W,add_unsigned,K;reflexivity.
Qed.
Theorem slkeep_refl m : PoolSlKeep m m.
Proof. constructor;[reflexivity|intros;reflexivity|intros o l Live;split;[exact Live|intros;reflexivity]]. Qed.
(** The pool-observation part of upstream SlKeep.of_frame.  Equality of
    both physical arrays and both frontiers is sufficient; callers derive
    these equations from their actual disjoint writes. *)
Theorem slkeep_pool_frame m final :
 words final(tier0 0)=words m(tier0 0) ->
 words final(Tiered 0 true)=words m(Tiered 0 true) ->
 poolTop final=poolTop m -> poolSavedTop final=poolSavedTop m -> PoolSlKeep m final.
Proof.
 intros Low High Top Saved;constructor;[exact Top| |].
 - intros x Above Range Tier;unfold poolVirtualAt.
   rewrite(name_pool_read_frame m final Low High);reflexivity.
 - intros o l Live;split.
   + unfold PoolSliceLive;rewrite Top,Saved;exact Live.
   + intros k Inside;unfold poolVirtualRead,poolVirtualAt.
     rewrite(name_pool_read_frame m final Low High);reflexivity.
Qed.
Theorem slkeep_trans m middle final :
 PoolSlKeep m middle -> PoolSlKeep middle final -> PoolSlKeep m final.
Proof.
 intros A B;constructor.
 - rewrite(slkeep_top _ _ B);exact(slkeep_top _ _ A).
 - intros x Above Range Tier;rewrite(slkeep_above _ _ B x).
   + exact(slkeep_above _ _ A x Above Range Tier).
   + rewrite(slkeep_top _ _ A);exact Above.
   + exact Range.
   + rewrite(slkeep_top _ _ A);exact Tier.
 - intros o l Live;destruct(slkeep_live _ _ A o l Live)as[First Reads].
   destruct(slkeep_live _ _ B o l First)as[Last Reads'];split;[exact Last|].
   intros k K;rewrite(Reads' k K);exact(Reads k K).
Qed.
Theorem grow0_slkeep m final : PoolOK m -> PoolGrow0 m final -> PoolSlKeep m final.
Proof.
 intros Pool Growth;constructor.
 - exact(grow0_top m final Growth).
 - intros x Above Range Tier.
   assert(High:1099511627776<=Z.of_nat x).
   { pose proof(grow0_scratch_top _ _ Growth);lia. }
   assert(X:U(W(Z.of_nat x))=Z.of_nat x).
   { apply word_constant_value;unfold wordModulus;lia. }
   rewrite !pool_virtual_at_inside by exact Range.
   unfold poolRead;rewrite(pool_tier_high(W(Z.of_nat x))ltac:(rewrite X;lia)).
   change(Some(readWord final(Tiered 0 true)(poolIndex(W(Z.of_nat x))))=
    Some(readWord m(Tiered 0 true)(poolIndex(W(Z.of_nat x))))).
   unfold readWord;rewrite(grow0_high_array m final Growth);reflexivity.
 - intros o l Live;split;[exact(grow0_slice m final o l Growth Live)|].
   intros k Inside;pose proof(pool_ok_top m Pool)as Top.
   assert(Bound:U o+Z.of_nat k<2199023255552).
   { destruct Live as[Limit Life];pose proof(U_range l);lia. }
   rewrite !pool_virtual_read_address by exact Bound.
   exact(grow0_live_read m final o l k Pool Growth Live Inside).
Qed.
Theorem slkeep_live_words m final o l : PoolOK m -> PoolSlKeep m final ->
 PoolSliceLive m o l -> poolWords final o l=poolWords m o l.
Proof.
 intros Pool Keep Live;unfold poolWords.
 change(W 0)with(W(Z.of_nat 0));rewrite !pool_words_sequence.
 apply map_ext_in;intros k Inside;apply in_seq in Inside.
 assert(K:(k<Z.to_nat(U l))%nat)by lia.
 pose proof(proj2(slkeep_live _ _ Keep o l Live)k K)as Reads.
 assert(Bound:U o+Z.of_nat k<2199023255552).
 { pose proof(pool_ok_top m Pool);destruct Live as[Limit Life];pose proof(U_range l);lia. }
 rewrite !pool_virtual_read_address in Reads by exact Bound;exact Reads.
Qed.
Theorem slkeep_live_bytes m final o l : PoolOK m -> PoolSlKeep m final ->
 PoolSliceLive m o l -> namePoolBytes final o l=namePoolBytes m o l.
Proof.
 intros Pool Keep Live;rewrite !name_pool_bytes_words,(slkeep_live_words m final o l Pool Keep Live);reflexivity.
Qed.

End AguaLArenaPoolGrow0.
Print Assumptions AguaLArenaPoolGrow0.grow0_live_words.
Print Assumptions AguaLArenaPoolGrow0.grow0_pool_ok.
Print Assumptions AguaLArenaPoolGrow0.grow0_slkeep.
Print Assumptions AguaLArenaPoolGrow0.slkeep_trans.
Print Assumptions AguaLArenaPoolGrow0.slkeep_live_bytes.
