(** The complete optimized string writer changes only pool cells and the
    single CTL[0] frontier.  It preserves all other control reads and sizes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaPool AguaLArenaMemory
 AguaLArenaGrowthFrame AguaLArenaWriteRecord AguaLFrontEscapeCursor AguaLFrontStrPutModel AguaLFrontStringLoopFrame.
Import X64Words AguaL AguaLBceState AguaLArenaPool AguaLArenaMemory AguaLArenaGrowthFrame
 AguaLArenaWriteRecord AguaLFrontEscapeCursor AguaLFrontStrPutModel AguaLFrontStringLoopFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontStringWriteFrame.
Record StringWriteFrame m final : Prop := {
 string_frame_bytes:forall a,bytes final a=bytes m a;
 string_frame_globals:forall g,globals final g=globals m g;
 string_frame_sizes:forall a,List.length(words final a)=List.length(words m a);
 string_frame_arrays:forall a,arr a<>0%nat -> a<>tier0 1 -> words final a=words m a;
 string_frame_control:forall i,i<>W 0 -> readWord final(tier0 1)i=readWord m(tier0 1)i
}.
Local Opaque word U W add sub.
Theorem str_put_model_frame fuel classes m start ending values final :
 strPutEscapeModel fuel classes m start ending=Some(values,final) -> StringWriteFrame m final.
Proof.
 unfold strPutEscapeModel;intro Run;
 destruct(escapeLoopModel fuel m classes(poolTop m)(poolTier(poolTop m))(poolIndex(poolTop m))ending start(W 0))
 as[[count after]|]eqn:Loop;[|discriminate].
 injection Run as Values Final;subst final.
 pose proof(escape_loop_growth _ _ _ _ _ _ _ _ _ _ Loop)as Frame;constructor.
 - intro a;cbn[set64 bytes];apply(growth_bytes _ _ _ Frame).
 - intro g;cbn[set64 globals];apply(growth_globals _ _ _ Frame).
 - intro a;rewrite size_set64;apply(growth_sizes _ _ _ Frame).
 - intros a Pool Ctl;rewrite words_set64_other by exact Ctl.
   apply(growth_words _ _ _ Frame);intro Same;apply(f_equal arr)in Same;apply Pool;exact Same.
 - intros i Outside;rewrite read_word_set64_index by (intro E;apply Outside;symmetry;exact E).
   unfold readWord;rewrite(growth_words _ _ _ Frame);[reflexivity|].
   intro Same;apply(f_equal arr)in Same;discriminate.
Qed.
Print Assumptions str_put_model_frame.
End AguaLFrontStringWriteFrame.
