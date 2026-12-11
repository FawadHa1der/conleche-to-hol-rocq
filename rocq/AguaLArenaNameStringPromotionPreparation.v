(** Source-only composition of exact pi_nstr execution with copy preparation.
    The original PoolOK, complete two-tier NameStores, NameStringSlices and
    valid StringQuery are explicit assumptions. The actual optional copy
    establishes the same name context and a low query BEFORE the flag clear.

    Grow0 is concluded only for the taken scratch-copy branch, and always
    relates the ORIGINAL memory to its actual copy result. The no-copy case
    has an identity frame and SlKeep; it need not have a scratch top.
    The raw original flag word is restored after the actual interner call.

    No NameStores/NPromotionWF/NWF is asserted of the flag-cleared image or
    final interner result. Physical reflag transport, persistent interning
    preservation of eleven transient clauses, and epoch-aware scratch_reset
    remain separate obligations before full NWF restoration. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLCoreGrowth AguaLArenaMemory
 AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPoolGrow0
 AguaLArenaNameGraph AguaLArenaNameStores AguaLArenaNameStringSlices
 AguaLArenaPoolCopy0Facts AguaLArenaPoolCopy0StringQuery AguaLTypedNameStringQuery
 AguaLArenaNameStringPromotionBracket AguaCheckerSourcePart040 AguaCheckerSourcePart041.
Import ListNotations X64Words AguaL AguaLCoreGrowth AguaLArenaMemory
 AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPoolGrow0
 AguaLArenaNameGraph AguaLArenaNameStores AguaLArenaNameStringSlices
 AguaLArenaPoolCopy0Facts AguaLArenaPoolCopy0StringQuery AguaLTypedNameStringQuery
 AguaLArenaNameStringPromotionBracket.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNameStringPromotionPreparation.
Local Opaque word byte U W set64 poolTier.

Lemma pi_nstr_low_true offset : piNStrLow offset=true -> U offset<1099511627776.
Proof.
 intro Low;unfold piNStrLow in Low;apply X64Words.eqb_spec in Low.
 pose proof(pool_tier_unsigned offset)as Tier;rewrite Low,zero_unsigned in Tier.
 pose proof(Z.div_mod(U offset)1099511627776 ltac:(lia))as Division.
 pose proof(Z.mod_pos_bound(U offset)1099511627776 ltac:(lia))as Remainder;lia.
Qed.

Lemma pi_nstr_low_false offset : piNStrLow offset=false -> 1099511627776<=U offset.
Proof.
 intro High;destruct(Z_lt_ge_dec(U offset)1099511627776)as[Low|HighBound];[|lia].
 unfold piNStrLow in High;rewrite(pool_tier_low offset Low),X64Words.eqb_refl in High.
 discriminate.
Qed.

Record PiNStrPreparation graph original offset length payload ready : Prop := {
 pi_prepared_low : U(locals ready 1)<1099511627776;
 pi_prepared_query : StringQuery(heap ready)(locals ready 1)length payload;
 pi_prepared_stores : NameStores graph(heap ready);
 pi_prepared_slices : NameStringSlices(heap ready);
 pi_prepared_pool : PoolOK(heap ready);
 pi_prepared_frame : PoolCopyFrame original(heap ready);
 pi_prepared_keep : PoolSlKeep original(heap ready);
 pi_prepared_flag : scratchFlag(heap ready)=scratchFlag original;
 pi_prepared_kind : (heap ready=original /\ locals ready 1=offset) \/
   ScratchCopy0Result original offset length(heap ready)
}.

Theorem pi_nstr_copy_name_context graph p fuel state ready payload :
 lookup p "pool_copy0"=Some AguaCheckerSourceFn1314 ->
 lookup p "pool_alloc0"=Some AguaCheckerSourceFn1312 ->
 PoolOK(heap state) -> StringQuery(heap state)(locals state 1)(locals state 2)payload ->
 NameStringSlices(heap state) -> NameStores graph(heap state) ->
 PiNStrCopyReady p(exec p fuel)state ready ->
 PiNStrPreparation graph(heap state)(locals state 1)(locals state 2)payload ready.
Proof.
 intros Copy Alloc Pool Query Slices Stores Path.
 destruct Path as[Low|values after High Call].
 - constructor.
   + exact(pi_nstr_low_true(locals state 1)Low).
   + exact Query.
   + exact Stores.
   + exact Slices.
   + exact Pool.
   + apply copy_frame_refl.
   + apply slkeep_refl.
   + reflexivity.
   + left;split;reflexivity.
 - destruct(pool_copy0_literal_name_context graph p fuel state
     (locals state 1)(locals state 2)payload values after Copy Alloc Pool Query
     (pi_nstr_low_false(locals state 1)High)Slices Stores Call)
     as[Locals[Values[Low[NewQuery[AfterStores[AfterSlices[OldQueries Result]]]]]]].
   subst values;cbn[setLocs hd tl setLoc heap locals Nat.eqb].
   constructor.
   + exact Low.
   + exact NewQuery.
   + exact AfterStores.
   + exact AfterSlices.
   + exact(scratch_copy_pool_ok _ _ _ _ Result).
   + exact(grow0_frame _ _(scratch_copy_growth _ _ _ _ Result)).
   + exact(scratch_copy_old_keep _ _ _ _ Result).
   + exact(scratch_copy_flag _ _ _ _ Result).
   + right;exact Result.
Qed.

(** This theorem retains actual nested calls as derived conclusions. It
    neither assumes nor concludes that the cleared-state interner refines
    a typed persistent operation; that next correspondence needs reflagging.
    Success includes the final checked store, so only successful executions
    have the asserted exact-word restoration. *)
Theorem pi_nstr_literal_prepared graph p totalFuel state parent offset length payload returned final :
 lookup p "pi_nstr"=Some AguaCheckerSourceFn1282 ->
 lookup p "pool_copy0"=Some AguaCheckerSourceFn1314 ->
 lookup p "pool_alloc0"=Some AguaCheckerSourceFn1312 ->
 PoolOK(heap state) -> StringQuery(heap state)offset length payload ->
 NameStringSlices(heap state) -> NameStores graph(heap state) ->
 invoke p(exec p totalFuel)"pi_nstr"[parent;offset;length]state=Ok(returned,final) ->
 locals final=locals state /\
 exists fuel ready saved values after,totalFuel=Datatypes.S fuel /\
 PiNStrCopyReady p(exec p fuel)(State(heap state)(localsInit[parent;offset;length]))ready /\
 PiNStrBracket p(exec p fuel)ready saved values after /\
 PiNStrPreparation graph(heap state)offset length payload ready /\
 locals ready 0=parent /\ locals ready 2=length /\
 returned=[hd(W 0)values] /\
 heap final=set64(heap after)(tier0 1)(W 1)saved /\
 saved=scratchFlag(heap state) /\ scratchFlag(heap final)=scratchFlag(heap state).
Proof.
 intros Lookup Copy Alloc Pool Query Slices Stores Run.
 destruct(pi_nstr_literal_success p totalFuel state parent offset length returned final Lookup Run)
   as[Locals[fuel[ready[saved[values[after[Fuel[Path[Bracket[Parent[Length[Values Memory]]]]]]]]]]]].
 pose proof(pi_nstr_copy_name_context graph p fuel
   (State(heap state)(localsInit[parent;offset;length]))ready payload
   Copy Alloc Pool Query Slices Stores Path)as Prepared.
 change(PiNStrPreparation graph(heap state)offset length payload ready)in Prepared.
 destruct(pi_nstr_bracket_words p(exec p fuel)ready saved values after Bracket)
   as[Saved[Clear Restored]].
 assert(Original:saved=scratchFlag(heap state)).
 { rewrite <-Saved;exact(pi_prepared_flag _ _ _ _ _ _ Prepared). }
 assert(FinalFlag:scratchFlag(heap final)=scratchFlag(heap state)).
 { rewrite Memory,<-Original;exact Restored. }
 split;[exact Locals|exists fuel,ready,saved,values,after].
 split;[exact Fuel|split;[exact Path|split;[exact Bracket|split;[exact Prepared|]]]].
 split;[exact Parent|split;[exact Length|split;[exact Values|]]].
 split;[exact Memory|split;assumption].
Qed.

End AguaLArenaNameStringPromotionPreparation.
Print Assumptions AguaLArenaNameStringPromotionPreparation.pi_nstr_copy_name_context.
Print Assumptions AguaLArenaNameStringPromotionPreparation.pi_nstr_literal_prepared.
