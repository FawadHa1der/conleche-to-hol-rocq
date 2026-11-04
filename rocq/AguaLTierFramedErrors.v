(** Error propagation through cached, simple, and spilled tier scheduling.
    Reordering a simple tier is justified by its total source evaluation. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Frames X64FrameExit AguaL AguaLTemps
  AguaLOperands AguaLCompileExpr AguaLTier AguaLExprFacts AguaLExprContract AguaLExprCorrect
  AguaLTierIndex AguaLFramedErrorContract AguaLErrorFacts AguaLExprBinaryFrames.
Import ListNotations X64Words X64 X64Frames X64FrameExit AguaLTemps AguaLOperands
  AguaLCompileExpr AguaLTier AguaLExprFacts AguaLExprContract AguaLExprCorrect AguaLTierIndex
  AguaLFramedErrorContract AguaLErrorFacts AguaLExprBinaryFrames.
Set Implicit Arguments.
Module AguaLTierFramedErrors.
Theorem tier_prefix_framed ctx w l root t i k budget d :
  FramedErrorCorrect ctx w l t -> FramedErrorCorrect ctx w l i ->
  ((exists err,AguaL.evalE t l=AguaL.Error err) \/ (exists err,AguaL.evalE i l=AguaL.Error err)) ->
  Pre ctx w l d root k budget -> tempsE root=tierTemps t i ->
  Facts ctx w l d t -> Facts ctx w l d i ->
  Safe ctx w l d t (footprint ctx d root k) -> Safe ctx w l d i (footprint ctx d root k) ->
  Layouts ctx t -> Layouts ctx i ->
  FrameExits (tierPrefix ctx t i k) "ca_error"%string (footprint ctx d root k) d.
Proof.
  intros IHT IHI Fail P Temp FT FI ST SI LT LI.
  unfold tierPrefix; destruct (isT ctx t) eqn:Cached.
  - pose proof (@isT_simple ctx t Cached) as Simple.
    assert (BadI : exists err,AguaL.evalE i l=AguaL.Error err).
    { destruct Fail as [[err E]|H]; [exfalso; eapply simple_no_error; eauto|exact H]. }
    destruct BadI as [err E].
    replace (footprint ctx d root k) with (footprint ctx d i k) by (unfold footprint; unfold tierTemps in Temp; rewrite Simple in Temp; now rewrite Temp).
    eapply IHI; [exact E|].
    eapply pre_initial_child; [exact P|lia| |exact FI|exact SI|exact LI].
    unfold tierTemps in Temp; rewrite Simple in Temp; lia.
  - destruct (loadInto (leafContext ctx) RDX t) as [ld|] eqn:Load.
    + pose proof (@loadInto_simple (leafContext ctx) RDX t ld Load) as Simple.
      assert (BadI : exists err,AguaL.evalE i l=AguaL.Error err).
      { destruct Fail as [[err E]|H]; [exfalso; eapply simple_no_error; eauto|exact H]. }
      destruct BadI as [err E]; rewrite <-app_assoc; eapply child_error_framed;
        [exact IHI|exact E|exact P| |exact FI|exact SI|exact LI].
      unfold tierTemps in Temp; rewrite Simple in Temp; lia.
    + pose proof (@loadInto_complex (leafContext ctx) RDX t Load) as Complex.
      unfold tierTemps in Temp; rewrite Complex in Temp.
      rewrite <-!app_assoc; destruct (AguaL.evalE t l) as [u|errT] eqn:ET.
      * assert (BadI : exists err,AguaL.evalE i l=AguaL.Error err).
        { destruct Fail as [[err E]|H]; [discriminate|exact H]. }
        destruct BadI as [err E]; eapply spill_right_framed;
          [exact IHI|exact ET|exact E|exact P|exact Temp|exact FT|exact FI|exact ST|exact SI|exact LT|exact LI].
      * eapply child_error_framed; [exact IHT|exact ET|exact P| |exact FT|exact ST|exact LT].
        rewrite Temp; apply Nat.le_max_l.
Qed.
Theorem tier_error_framed ctx w l root t i k budget d err tail (action : word -> word -> AguaL.result word) :
  FramedErrorCorrect ctx w l t -> FramedErrorCorrect ctx w l i ->
  AguaL.bind (AguaL.evalE t l) (fun u=>AguaL.bind (AguaL.evalE i l) (action u))=AguaL.Error err ->
  Pre ctx w l d root k budget -> tempsE root=tierTemps t i ->
  Facts ctx w l d t -> Facts ctx w l d i ->
  Safe ctx w l d t (footprint ctx d root k) -> Safe ctx w l d i (footprint ctx d root k) ->
  Layouts ctx t -> Layouts ctx i ->
  (forall u j x,AguaL.evalE t l=AguaL.Ok u -> Frame (footprint ctx d root k) d x ->
    regs x RAX=j -> regs x (tierReg ctx t)=tierBit u -> action u j=AguaL.Error err ->
    FrameExits tail "ca_error"%string (footprint ctx d root k) x) ->
  FrameExits (tierPrefix ctx t i k++tail) "ca_error"%string (footprint ctx d root k) d.
Proof.
  intros IHT IHI Eval P Temp FT FI ST SI LT LI Tail.
  destruct (AguaL.evalE t l) as [u|errT] eqn:ET; [destruct (AguaL.evalE i l) as [j|errI] eqn:EI|].
  - cbn [AguaL.bind] in Eval.
    eapply frame_exits_prefix.
    + eapply tier_index_correct; [apply compileE_correct|apply compileE_correct|exact ET|exact EI|exact P|exact Temp|exact FT|exact FI|exact ST|exact SI|exact LT|exact LI].
    + intros x [F [Index Mask]]; split; [exact F|exact (Tail u j x eq_refl F Index Mask Eval)].
  - apply frame_exits_suffix; eapply tier_prefix_framed;
      [exact IHT|exact IHI|right; exists errI; exact EI|exact P|exact Temp|exact FT|exact FI|exact ST|exact SI|exact LT|exact LI].
  - apply frame_exits_suffix; eapply tier_prefix_framed;
      [exact IHT|exact IHI|left; exists errT; exact ET|exact P|exact Temp|exact FT|exact FI|exact ST|exact SI|exact LT|exact LI].
Qed.
Print Assumptions tier_error_framed.
End AguaLTierFramedErrors.
