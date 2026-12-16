(** An independent fallback state from the octets of one file.
    This synthetic image witnesses ImageAt, not a full ELF loader.
    Leave all out-of-image bytes absent except the CALL and jobs slots. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CallHoare X64SetupStoreBytes
  X64ELFMapping X64OutputSteps X64OutputFrame X64OutputCalls X64MainMapRoute
  X64MainJointFrame AguaLPhysicalLayout.
Import ListNotations X64Words X64 X64Memory X64CallHoare X64SetupStoreBytes
  X64ELFMapping X64OutputSteps X64OutputFrame X64OutputCalls X64MainMapRoute
  X64MainJointFrame AguaLPhysicalLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MainJointImage.

Definition selectedBytes f b : memory := fun q =>
  let a := U q - b in
  if (0 <=? a) && (a <? 1493968) then Some (octet f a)
  else if (1498064 <=? a) && (a <? 2633170) then Some (octet f (a-4096))
       else None.

Definition initialMemory f b sp mode :=
  seed (seed (selectedBytes f b) sp (W 0)) (sp+40)%nat mode.

Definition initialData f b sp mode path desc d :=
  setMem (setReg (setReg (setReg d RSP (address (sp+8))) R12 path) RBP desc)
    (initialMemory f b sp mode).

Local Opaque W U load store.

Lemma selected_image f b sp :
  StackRoom b sp -> ImageAt f b (selectedBytes f b).
Proof.
  intros (Low & Above & Top) a p Range. unfold selectedBytes. cbn zeta.
  rewrite site_value by (unfold Offsets in Range; lia).
  replace (a+b-b) with a by lia.
  destruct Range as [[Read ->]|[Text ->]].
  - rewrite (proj2 (Z.leb_le 0 a) ltac:(lia)), (proj2 (Z.ltb_lt a 1493968) ltac:(lia)).
    reflexivity.
  - rewrite (proj2 (Z.ltb_ge a 1493968) ltac:(lia)),
      (proj2 (Z.leb_le 0 a) ltac:(lia)),
      (proj2 (Z.leb_le 1498064 a) ltac:(lia)), (proj2 (Z.ltb_lt a 2633170) ltac:(lia)).
    reflexivity.
Qed.

Theorem fallback_state f b sp mode path desc d :
  StackRoom b sp ->
  Fallback f b sp mode path desc (initialMemory f b sp mode) (initialData f b sp mode path desc d).
Proof.
  intro Stack. pose proof (selected_image f b sp Stack) as Image.
  destruct Stack as (Low & Above & Top).
  set (s := initialData f b sp mode path desc d).
  assert (Pos : regs s RSP = address (sp+8)) by reflexivity.
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Pos|].
  split; [exact (seed_read (seed (selectedBytes f b) sp (W 0)) (sp+40)%nat mode)|].
  split; [reflexivity|]. split.
  - change (ImageAt f b (initialMemory f b sp mode)). unfold initialMemory, seed.
    apply keep_store; [exact Low|lia|lia|].
    apply keep_store; [exact Low|lia|lia|exact Image].
  - exists (U (W 0)). rewrite (stack_slot sp s Pos).
    change (load 8 (initialMemory f b sp mode) (address sp) = Some (U (W 0))).
    unfold initialMemory. rewrite (seed_local sp (sp+40)%nat sp
      (seed (selectedBytes f b) sp (W 0)) mode Top ltac:(lia) ltac:(lia) ltac:(lia)).
    exact (seed_read _ _ _).
Qed.

End X64MainJointImage.
Print Assumptions X64MainJointImage.selected_image X64MainJointImage.fallback_state.
