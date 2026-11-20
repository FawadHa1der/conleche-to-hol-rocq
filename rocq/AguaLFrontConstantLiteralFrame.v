(** Constant creation preserves the allocation bounds of every old literal,
    across both its pool-writing prefix and final constructor interning. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
 AguaLArenaStoreReadFrame AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame AguaLArenaLiteralPoolBounded
 AguaLFrontUniverseListStateFrame AguaLFrontConstantStateFrame AguaLFrontConstantPrefixFrame.
Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
 AguaLArenaStoreReadFrame AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame AguaLArenaLiteralPoolBounded
 AguaLFrontUniverseListStateFrame AguaLFrontConstantStateFrame AguaLFrontConstantPrefixFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontConstantLiteralFrame.
Theorem read_frame_literal_bound m final:StoreReadFrame(constructorSchema CLit)m final->poolTop final=poolTop m->
 LiteralPoolBounded m->LiteralPoolBounded final.
Proof.
 intros Frame Top Bounds t i Tier Index;rewrite(read_frame_count _ _ _ Frame t Tier)in Index.
 rewrite !(read_framed_field _ m final t i _ Frame),Top;exact(Bounds t i Tier Index).
Qed.
Theorem universe_list_literal_bound m final:ExtraConstructorFrame CLevels 58 m final->LiteralPoolBounded m->LiteralPoolBounded final.
Proof.
 intro Frame;apply read_frame_literal_bound.
 - apply extra_store_read_frame with(c:=CLevels)(col:=58%nat);try discriminate;exact Frame.
 - exact(universe_list_extra_top m final Frame).
Qed.
Theorem constant_literal_bound m final:ExtraConstructorFrame CConst 60 m final->LiteralPoolBounded m->LiteralPoolBounded final.
Proof.
 intro Frame;apply read_frame_literal_bound.
 - apply extra_store_read_frame with(c:=CConst)(col:=60%nat);try discriminate;exact Frame.
 - exact(constant_extra_top m final Frame).
Qed.
Theorem constant_prefix_literal_bound m final:ConstantPrefixFrame m final->LiteralPoolBounded m->LiteralPoolBounded final.
Proof.
 intros[written[Pool[Prefix[Top Intern]]]]Bounds;apply universe_list_literal_bound with(m:=written);[exact Intern|].
 exact(literal_pool_bounded_string m written Pool Top Bounds).
Qed.
End AguaLFrontConstantLiteralFrame.
Print Assumptions AguaLFrontConstantLiteralFrame.constant_prefix_literal_bound.
