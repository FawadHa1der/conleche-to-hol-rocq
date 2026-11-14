(** Successful optimized string-loop iterations mutate only their selected
    pool tier.  The frame follows the actual copy and UTF-8 update functions. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLHeapUpdateDomains AguaLArenaPool
 AguaLArenaGrowthFrame AguaLFrontEscapeRun AguaLFrontEscapeRunFacts AguaLFrontEscapeCursor
 AguaLFrontUtf8Model AguaLFrontUtf8Growth.
Import ListNotations X64Words AguaL AguaLBceState AguaLHeapUpdateDomains AguaLArenaPool
 AguaLArenaGrowthFrame AguaLFrontEscapeRun AguaLFrontEscapeRunFacts AguaLFrontEscapeCursor
 AguaLFrontUtf8Model AguaLFrontUtf8Growth.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontEscapeGrowth.
Local Opaque word U W add sub scanN.
Lemma escape_run_growth m classes tier base ending index count :
 GrowthFrame(tierA 0 tier)m(escapeRunMemory m classes tier base ending index count).
Proof.
 pose proof(escape_run_update m classes tier base ending index count)as Update;constructor.
 - intros a Apart;exact(word_update_other Update Apart).
 - intro a;exact(word_update_bytes Update a).
 - intro g;exact(word_update_globals Update g).
 - intro a;unfold escapeRunMemory;apply(proj2(size_copy8w _ _ _ _ _ _)a).
Qed.
Lemma escape_tail_growth m top ending index count cursor :
 escapeTailModel m top ending index count=Some cursor ->
 GrowthFrame(tierA 0(poolTier top))m(escapeMemory cursor).
Proof.
 unfold escapeTailModel;destruct(U index<?U ending).
 - destruct(AguaLFrontEscapeModel.AguaLFrontEscapeModel.escapeOneModel m ending index)
   as[|ok[|cp[|next rest]]];try discriminate;destruct rest;try discriminate.
   destruct(eqb ok(W 0));[discriminate|].
   destruct(utf8PutModel m top count cp)as[[advanced final]|]eqn:Write;[|discriminate].
   destruct(U next<=?U index);[discriminate|].
   intro Run;injection Run as C;subst cursor;cbn[escapeMemory];eapply utf8_put_growth;exact Write.
 - intro Run;injection Run as C;subst cursor;apply growth_frame_refl.
Qed.
Lemma escape_step_growth m classes top base ending index count cursor :
 escapeStepModel m classes top (poolTier top) base ending index count=Some cursor ->
 GrowthFrame(tierA 0(poolTier top))m(escapeMemory cursor).
Proof.
 intro Run;unfold escapeStepModel in Run;eapply growth_frame_trans;
 [apply escape_run_growth|apply escape_tail_growth in Run;exact Run].
Qed.
Print Assumptions escape_step_growth.
End AguaLFrontEscapeGrowth.
