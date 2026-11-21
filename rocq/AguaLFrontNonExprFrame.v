(** Name/level arena and name/level ID publication preserve the full expression
    arena, literal/list stores, pool and expression source-ID storage. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLArenaMemoLayout
 AguaLArenaStoreReadFrame AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame AguaLFrontIdFrame AguaLFrontTableFrame.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLArenaMemoLayout
 AguaLArenaStoreReadFrame AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame AguaLFrontIdFrame AguaLFrontTableFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNonExprFrame.
Definition ExprResourceConstructor c:=constructorKind c=ExprKind \/c=CLevels.
Definition NameLevelConstructor c:=constructorKind c=NameKind \/constructorKind c=LevelKind.
Definition NameLevelColumn col:=col=55%nat \/col=56%nat \/col=57%nat.
Record NonExprFrame m final:Prop:={
 nonexpr_store:forall c,ExprResourceConstructor c->StoreReadFrame(constructorSchema c)m final;
 nonexpr_arrays:forall a,arr a=0%nat \/arr a=58%nat \/arr a=59%nat \/arr a=60%nat \/arr a=62%nat->words final a=words m a;
 nonexpr_top:poolTop final=poolTop m;
 nonexpr_ids:FrontTableFrame 66(W 72)(MemoSchema 74(W 68))m final
}.
Theorem nonexpr_extra_frame c col m final:NameLevelConstructor c->NameLevelColumn col->ExtraConstructorFrame c col m final->NonExprFrame m final.
Proof.
 intros Kind Column Frame;constructor.
 - intros d Other;apply extra_store_read_frame with(c:=c)(col:=col);try exact Frame.
   + intro Same;subst c;unfold NameLevelConstructor,ExprResourceConstructor in *;destruct Other as[Eq|Eq].
     * rewrite Eq in Kind;destruct Kind;discriminate.
     * subst d;destruct Kind;discriminate.
   + destruct Column as[->|[->| ->]];destruct d;discriminate.
   + destruct Column as[->|[->| ->]];destruct d;discriminate.
 - intros a Which;apply(extra_arrays _ _ _ _ Frame).
   + destruct Which as[H|[H|[H|[H|H]]]];rewrite H;destruct Column as[->|[->| ->]];discriminate.
   + destruct Which as[H|[H|[H|[H|H]]]];rewrite H;destruct c;discriminate.
   + destruct Which as[H|[H|[H|[H|H]]]];rewrite H;destruct c;discriminate.
   + intro E;apply(f_equal arr)in E;cbn[arr tier0]in E;destruct Which as[H|[H|[H|[H|H]]]];congruence.
 - unfold poolTop;apply(extra_control _ _ _ _ Frame);destruct c;discriminate.
 - constructor.
   + apply(extra_arrays _ _ _ _ Frame);try(destruct c;discriminate);destruct Column as[->|[->| ->]];discriminate.
   + apply(extra_control _ _ _ _ Frame);destruct c;discriminate.
   + split;[apply(extra_arrays _ _ _ _ Frame);try(destruct c;discriminate);destruct Column as[->|[->| ->]];discriminate|split].
     * apply(extra_control _ _ _ _ Frame);destruct c;discriminate.
     * exact(extra_control_size _ _ _ _ Frame).
Qed.
Theorem nonexpr_id_frame m final:FrontIdFrame m final->NonExprFrame m final.
Proof.
 intro Frame;constructor.
 - intros c _;exact(front_id_store_frame c m final Frame).
 - intros a Which;apply(front_id_arrays _ _ Frame).
   + destruct Which as[H|[H|[H|[H|H]]]];unfold FrontIdArray;rewrite H;cbn[In];intuition discriminate.
   + intro E;apply(f_equal arr)in E;cbn[arr tier0]in E;destruct Which as[H|[H|[H|[H|H]]]];congruence.
 - unfold poolTop;apply(front_id_control _ _ Frame);unfold FrontIdCounter;cbn[In];intuition discriminate.
 - constructor.
   + apply(front_id_arrays _ _ Frame);[unfold FrontIdArray;cbn[In arr tier0];intuition discriminate|discriminate].
   + apply(front_id_control _ _ Frame);unfold FrontIdCounter;cbn[In];intuition discriminate.
   + split;[apply(front_id_arrays _ _ Frame);[unfold FrontIdArray;cbn[In arr tier0];intuition discriminate|discriminate]|split].
     * apply(front_id_control _ _ Frame);unfold FrontIdCounter;cbn[In];intuition discriminate.
     * apply(front_id_sizes _ _ Frame).
Qed.
Theorem nonexpr_frame_trans m middle final:NonExprFrame m middle->NonExprFrame middle final->NonExprFrame m final.
Proof.
 intros[A B C I][D E F J];constructor.
 - intros c Which;destruct(A c Which)as[A0 A1 A2 A3 A4];destruct(D c Which)as[D0 D1 D2 D3 D4];constructor.
   + now rewrite D0,A0.
   + now rewrite D1,A1.
   + now rewrite D2,A2.
   + intros t Tier;now rewrite(D3 t Tier),(A3 t Tier).
   + intro t;destruct(A4 t)as[AP AS];destruct(D4 t)as[DP DS];split;congruence.
 - intros a Which;now rewrite(E a Which),(B a Which).
 - now rewrite F,C.
 - eapply front_table_frame_trans;[exact I|exact J].
Qed.
End AguaLFrontNonExprFrame.
Print Assumptions AguaLFrontNonExprFrame.nonexpr_extra_frame.
Print Assumptions AguaLFrontNonExprFrame.nonexpr_id_frame.
