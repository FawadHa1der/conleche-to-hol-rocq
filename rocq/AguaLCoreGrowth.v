(** Physical growth invariants from pinned Arena/WhnfBase.lean and
    Arena/Pool.lean: LvlCnt, PoolGrew, BKept, StackKept and ModeOK.
    These describe the checker heap, not the compiler's native call stack. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaPool AguaLArenaPoolPrefix.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaPool AguaLArenaPoolPrefix.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLCoreGrowth.
Definition levelControls:list word:=[W 1;W 6;W 7;W 8;W 9;W 10;W 11;W 12;W 13;W 14;W 15;W 40;W 41].
Definition scratchFlag m:=readWord m(tier0 1)(W 1).
Definition CoreModeOK m:=scratchFlag m<>W 0 \/U(poolTop m)<1099511627776.
Record CoreLvlCnt m final:Prop:={
 level_flag:scratchFlag final=scratchFlag m;
 level_counts:forall x,In x levelControls->U(readWord m(tier0 1)x)<=U(readWord final(tier0 1)x)
}.
Record CorePoolGrew m final:Prop:={
 grew_top:U(poolTop m)<=U(poolTop final);
 grew_capacity:poolCapacity final=poolCapacity m;
 grew_below:PoolPrefixAgree m final(poolTop m);
 grew_levels:CoreLvlCnt m final;
 grew_tier:U(poolTop final)<1099511627776 \/1099511627776<=U(poolTop m);
 grew_saved:poolSavedTop final=poolSavedTop m
}.
Definition spineTop m:=readWord m(tier0 1)(W 136).
Definition binderTop m:=readWord m(tier0 1)(W 137).
Definition CoreBKept m final:=binderTop final=binderTop m /\
 List.length(words final(tier0 145))=List.length(words m(tier0 145)) /\
 forall i,U i<U(binderTop m)->readWord final(tier0 145)i=readWord m(tier0 145)i.
Record CoreStackKept m final:Prop:={
 stack_top:spineTop final=spineTop m;
 stack_size:List.length(words final(tier0 144))=List.length(words m(tier0 144));
 stack_below:forall i,U i<U(spineTop m)->readWord final(tier0 144)i=readWord m(tier0 144)i;
 stack_binders:CoreBKept m final;
 stack_pool:CorePoolGrew m final
}.
Local Opaque U W.
Lemma levels_refl m:CoreLvlCnt m m.
Proof. constructor;intros;reflexivity. Qed.
Lemma levels_trans m middle final:CoreLvlCnt m middle->CoreLvlCnt middle final->CoreLvlCnt m final.
Proof.
 intros[A B][C D];constructor;[congruence|intros x In;specialize(B x In);specialize(D x In);lia].
Qed.
Lemma pool_refl m:CorePoolGrew m m.
Proof. constructor;try reflexivity;[apply pool_prefix_reflexive|apply levels_refl|lia]. Qed.
Lemma pool_trans m middle final:CorePoolGrew m middle->CorePoolGrew middle final->CorePoolGrew m final.
Proof.
 intros[A B C D E F][G H I J K L];constructor.
 - lia.
 - congruence.
 - intros address Before;rewrite(I address)by lia;exact(C address Before).
 - exact(levels_trans m middle final D J).
 - lia.
 - congruence.
Qed.
Theorem mode_grew m final:CoreModeOK m->CorePoolGrew m final->CoreModeOK final.
Proof.
 intros Mode Growth;unfold CoreModeOK in *;rewrite(level_flag _ _(grew_levels _ _ Growth)).
 pose proof(grew_tier _ _ Growth);intuition lia.
Qed.
Theorem slice_grew m final offset length:PoolSliceLive m offset length->CorePoolGrew m final->PoolSliceLive final offset length.
Proof.
 intros[Bound Live]Growth;pose proof(grew_top _ _ Growth);pose proof(grew_tier _ _ Growth).
 unfold PoolSliceLive;rewrite(grew_saved _ _ Growth);split;lia.
Qed.
Lemma binders_refl m:CoreBKept m m.
Proof. repeat split;intros;reflexivity. Qed.
Lemma binders_trans m middle final:CoreBKept m middle->CoreBKept middle final->CoreBKept m final.
Proof.
 intros[A[B C]][D[E F]];split;[congruence|split;[congruence|]].
 intros i Before;rewrite F;[exact(C i Before)|rewrite A;exact Before].
Qed.
Lemma stack_refl m:CoreStackKept m m.
Proof.
 constructor;[reflexivity|reflexivity|intros;reflexivity|apply binders_refl|apply pool_refl].
Qed.
Lemma stack_trans m middle final:CoreStackKept m middle->CoreStackKept middle final->CoreStackKept m final.
Proof.
 intros[A B C D E][F G H I J];constructor;try congruence.
 - intros i Before;rewrite H;[exact(C i Before)|rewrite A;exact Before].
 - exact(binders_trans m middle final D I).
 - exact(pool_trans m middle final E J).
Qed.
Theorem stacks_exact m final:spineTop final=spineTop m->binderTop final=binderTop m->
 words final(tier0 144)=words m(tier0 144)->words final(tier0 145)=words m(tier0 145)->
 CorePoolGrew m final->CoreStackKept m final.
Proof.
 intros Spine Binder SpineWords BinderWords Pool;constructor.
 - exact Spine.
 - rewrite SpineWords;reflexivity.
 - intros;unfold readWord;rewrite SpineWords;reflexivity.
 - split;[exact Binder|split;[rewrite BinderWords;reflexivity|]].
   intros;unfold readWord;rewrite BinderWords;reflexivity.
 - exact Pool.
Qed.
End AguaLCoreGrowth.
Print Assumptions AguaLCoreGrowth.pool_trans.
Print Assumptions AguaLCoreGrowth.mode_grew.
Print Assumptions AguaLCoreGrowth.slice_grew.
Print Assumptions AguaLCoreGrowth.stack_trans.
