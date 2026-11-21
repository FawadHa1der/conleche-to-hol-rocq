(** Permanent allocations and writes to freshly allocated records preserve
    the complete positive prefix that existed before the call. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontParamPutRoom AguaLFrontParamPutPrefix AguaLFrontInductivePermanentOwnership
 AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentExtension.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontParamPutRoom AguaLFrontParamPutPrefix AguaLFrontInductivePermanentOwnership
 AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentExtension.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductivePermanentAppend.
Record PermanentAppended m final:Prop:={
 permanent_appended_ready:ParamReady final;
 permanent_appended_growth:U(readWord m(tier0 68)(W 0))<=U(readWord final(tier0 68)(W 0));
 permanent_appended_frame:WordStoreFrame[68]%nat m final;
 permanent_appended_prefix:ParamPrefix m final(readWord m(tier0 68)(W 0))
}.
Local Opaque U W add.
Theorem permanent_appended_refl m:ParamReady m->PermanentAppended m m.
Proof. intro Ready;constructor;[exact Ready|lia|apply word_store_refl|intros i Bound;reflexivity]. Qed.
Theorem permanent_appended_trans m middle final:
 PermanentAppended m middle->PermanentAppended middle final->PermanentAppended m final.
Proof.
 intros Before After;constructor.
 - exact(permanent_appended_ready _ _ After).
 - pose proof(permanent_appended_growth _ _ Before);pose proof(permanent_appended_growth _ _ After);lia.
 - eapply word_store_trans;[exact(permanent_appended_frame _ _ Before)|exact(permanent_appended_frame _ _ After)].
 - intros i Bound;rewrite(permanent_appended_prefix _ _ After i);[exact(permanent_appended_prefix _ _ Before i Bound)|].
   pose proof(permanent_appended_growth _ _ Before);lia.
Qed.
Theorem permanent_appended_preserved m middle final q size:
 PermanentAppended m middle->PermanentPreserved middle final q size->
 U(readWord m(tier0 68)(W 0))<U q->PermanentAppended m final.
Proof.
 intros Before After Fresh;constructor.
 - exact(proj1(permanent_preserved_owned _ _ _ _ After)).
 - rewrite(permanent_preserved_header _ _ _ _ After);exact(permanent_appended_growth _ _ Before).
 - eapply word_store_trans;[exact(permanent_appended_frame _ _ Before)|exact(permanent_preserved_frame _ _ _ _ After)].
 - intros i Bound;rewrite(permanent_preserved_outside _ _ _ _ After i);[exact(permanent_appended_prefix _ _ Before i Bound)|left;lia].
Qed.
Theorem permanent_appended_extended m middle final q size:
 PermanentAppended m middle->PermanentExtension middle final q size->
 U(readWord m(tier0 68)(W 0))<U q->PermanentAppended m final.
Proof.
 intros Before After Fresh;constructor.
 - exact(proj1(permanent_extended_owned _ _ _ _ After)).
 - pose proof(permanent_appended_growth _ _ Before);pose proof(permanent_extended_growth _ _ _ _ After);lia.
 - eapply word_store_trans;[exact(permanent_appended_frame _ _ Before)|exact(permanent_extended_frame _ _ _ _ After)].
 - intros i Bound;rewrite(permanent_extended_prefix _ _ _ _ After i).
   + exact(permanent_appended_prefix _ _ Before i Bound).
   + pose proof(permanent_appended_growth _ _ Before);lia.
   + left;lia.
Qed.
Theorem permanent_appended_owned m final q size:
 PermanentAppended m final->PermanentOwned m q size->PermanentOwned final q size.
Proof. intros Appended Owned;eapply permanent_owned_growth;[exact Owned|exact(permanent_appended_ready _ _ Appended)|exact(permanent_appended_growth _ _ Appended)]. Qed.
End AguaLFrontInductivePermanentAppend.
Print Assumptions AguaLFrontInductivePermanentAppend.permanent_appended_extended.
