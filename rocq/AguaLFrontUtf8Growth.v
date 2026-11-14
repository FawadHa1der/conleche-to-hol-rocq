(** The physical emitter writes exactly one pool tier, preserving every
    other word array, all input bytes and globals, and every array length. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaGrowthFrame AguaLFrontUtf8Model.
Import X64Words AguaL AguaLArenaPool AguaLArenaGrowthFrame AguaLFrontUtf8Model.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUtf8Growth.
Local Opaque word U W add sub.
Lemma utf8_writes_growth m tier q base values :
 GrowthFrame (tierA 0 tier) m (utf8Writes m tier q base values).
Proof.
 revert m q;induction values;intros m q;cbn[utf8Writes];[apply growth_frame_refl|].
 eapply growth_frame_trans;[apply growth_frame_store|apply IHvalues].
Qed.
Lemma utf8_put_growth m top count cp advanced final :
 utf8PutModel m top count cp=Some(advanced,final) -> GrowthFrame(tierA 0(poolTier top))m final.
Proof.
 unfold utf8PutModel;intro Run;destruct (_ <=? _)eqn:Bound;[discriminate|].
 injection Run as Count Final;subst final;apply utf8_writes_growth.
Qed.
Print Assumptions utf8_put_growth.
End AguaLFrontUtf8Growth.
