(** Only an actual nonconstant St64T reaching the physical scratch
    portion of a live CLevels slice remains to be justified. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLAbiLayout AguaLBceLoads AguaLProtectedArray
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingTempListAfterWrites AguaLPendingTempListPiScratch AguaLPendingTempListPiCells
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLAbiLayout AguaLBceLoads AguaLProtectedArray
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingTempListAfterWrites AguaLPendingTempListPiScratch AguaLPendingTempListPiCells.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiWrites.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram abiFuelM U W set64.
Lemma array k c s r t :
  arraySafeb 0 (fun _ => false) c = true ->
  step P (exec P k) c s = Ok (r,t) ->
  Kept (heap s) (heap t).
Proof.
  intros Clean Run. intros i o n _ _ _ Before. refine (stable _ _ _ o n Before).
  exact (exec_array_preserved 0 (fun _ => false) P (Datatypes.S k)
    ltac:(intros fn fd Impossible;discriminate) c s r t Clean Run (Tiered 0 true) eq_refl).
Qed.
Lemma copied k dest di source si n s r t :
  step P (exec P k) (Copy8W dest di source si n) s = Ok (r,t) ->
  Kept (heap s) (heap t).
Proof.
  intro Run. cbn [step] in Run.
  destruct (bind_ok Run) as [a [_ More]]. destruct (bind_ok More) as [x [_ Rest]].
  destruct (bind_ok Rest) as [y [_ Size]]. destruct (bind_ok Size) as [z [_ Done]].
  destruct (blockBound x z (words (heap s) a) && blockBound y z (src8 (heap s) source));
    [|discriminate Done].
  injection Done as Signal Last. subst t.
  intros i o len _ _ _ Fit0. exact (byte_copy a (src8 (heap s) source) o len
    (Z.to_nat (U z)) (heap s) x y Fit0).
Qed.

Section Actual.
Variables input pins : list X64Words.byte.
Hypothesis Store : Stores input pins.
Local Notation At := (site abiFuelM (loaded input pins)).
Lemma word_step owner k tier j e s r t :
  constant e || writers owner = true ->
  At owner (Datatypes.S k) (St64T 0 tier j e) s ->
  step P (exec P k) (St64T 0 tier j e) s = Ok (r,t) ->
  Kept (heap s) (heap t).
Proof.
  intros Safe Path0 Run. cbn [step] in Run.
  destruct (bind_ok Run) as [u [Tag More]]. destruct (bind_ok More) as [x [Index Rest]].
  destruct (bind_ok Rest) as [v [Value Done]].
  destruct (bound x (words (heap s) (tierA 0 u))) eqn:Slot;[|discriminate Done].
  injection Done as Signal Last. subst t.
  intros i o n Top Was Size Before. refine (store (heap s) (tierA 0 u) x v o n _ Before).
  intros Array Hit. destruct (constant e) eqn:Known.
  - intros _. exact (literal _ _ _ Known Value).
  - try rewrite Known in Safe. cbn [orb] in Safe.
    exact (Store _ _ _ _ _ _ _ _ _ _ _ _ Safe Known Path0 Tag Array Index Value Slot
      Top Was Size (proj1 (payload _ _ _ _ (inside _ _ _ _ Top Size)) Before) Hit).
Qed.

Lemma primary owner k c s r t :
  writes owner c = true ->
  At owner (Datatypes.S k) c s ->
  step P (exec P k) c s = Ok (r,t) ->
  Kept (heap s) (heap t).
Proof.
  destruct c as
    [|x e|a j e|a j e|a b|test a b|test a|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a tier j e];
    intros Safe Path0 Run;try match type of Run with
    | step _ _ ?code _ = _ => exact (array k code s r t Safe Run)
    end.
  - destruct a as [|a].
    + exact (word_step _ _ _ _ _ _ _ _ Safe Path0 Run).
    + exact (array k _ _ _ _ Safe Run).
  - exact (copied k _ _ _ _ _ _ _ _ Run).
Qed.

End Actual.
End AguaLPendingTempListPiWrites.
Print Assumptions AguaLPendingTempListPiWrites.primary.
