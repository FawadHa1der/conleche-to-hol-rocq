(** A complete name/level constructor write is a non-expression update;
    this derives the narrower frontend frame from its checked physical effect. *)
From ConLeche Require Import X64Words AguaL AguaLArenaProtectedMemory AguaLArenaProtectedObservations
 AguaLArenaExtraConstructorFrame AguaLFrontNonExprFrame.
Import X64Words AguaL AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaExtraConstructorFrame AguaLFrontNonExprFrame.
Unset Implicit Arguments.
Module AguaLFrontNameConstructorFrame.
Theorem name_constructor_nonexpr c m final:
 NameLevelConstructor c->ConstructorFrame c m final->NonExprFrame m final.
Proof.
 intros Kind Frame;apply(nonexpr_extra_frame c 55 m final Kind(or_introl eq_refl)).
 constructor.
 - intros a Extra Record Slots Control;apply(frame_arrays _ _ _ _ _ Frame);assumption.
 - exact(frame_control _ _ _ _ _ Frame).
 - exact(frame_sizes _ _ _ _ _ Frame(tier0 1)).
Qed.
End AguaLFrontNameConstructorFrame.
Print Assumptions AguaLFrontNameConstructorFrame.name_constructor_nonexpr.
