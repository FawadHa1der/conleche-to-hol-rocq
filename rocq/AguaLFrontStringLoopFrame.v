(** Finite optimized string-loop execution preserves all memory outside its
    selected pool tier, with no assumptions about the decoded contents. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaGrowthFrame
 AguaLFrontEscapeCursor AguaLFrontEscapeGrowth.
Import X64Words AguaL AguaLArenaPool AguaLArenaGrowthFrame AguaLFrontEscapeCursor AguaLFrontEscapeGrowth.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontStringLoopFrame.
Local Opaque word U W add sub.
Theorem escape_loop_growth fuel m classes top base ending index count finalCount final :
 escapeLoopModel fuel m classes top (poolTier top) base ending index count=Some(finalCount,final) ->
 GrowthFrame(tierA 0(poolTier top))m final.
Proof.
 revert m index count;induction fuel as[|fuel IH];intros m index count Run;[discriminate|].
 cbn[escapeLoopModel]in Run;destruct(U index<?U ending).
 - destruct(escapeStepModel m classes top(poolTier top)base ending index count)as[cursor|]eqn:Step;[|discriminate].
   eapply growth_frame_trans;[eapply escape_step_growth;exact Step|eapply IH;exact Run].
 - injection Run as Count Final;subst final;apply growth_frame_refl.
Qed.
Print Assumptions escape_loop_growth.
End AguaLFrontStringLoopFrame.
