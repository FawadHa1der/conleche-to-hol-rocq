(** The initial reader's installation and separation conditions follow
    from the single mapped image and its ABI separation. The input
    conditions below are the ordinary call, the size and length bounds
    and the pin prefix needed to enter this part of the checker. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Abi X64SetupStoreBytes X64TextImage
  X64DriverRomBlock X64ReaderPlacement X64ReaderEntry X64ReaderLate X64ReaderStores
  AguaLAbiCall AguaLCheckerImage
  AguaCheckerInlinedData.
Import ListNotations X64Words X64 X64Abi X64SetupStoreBytes X64TextImage
  X64DriverRomBlock X64ReaderPlacement X64ReaderEntry X64ReaderLate X64ReaderStores
  AguaLAbiCall AguaLCheckerImage.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ReaderInputs.

Local Opaque checkerText AguaCheckerInlinedData0001.

Theorem reader_inputs b d target base size ip pp sp input pins extra :
  AbiCall base size ip pp sp input pins target d ->
  driverNeed <= Z.of_nat size ->
  Z.of_nat (List.length input) < halfModulus ->
  Z.of_nat (List.length pins) < halfModulus ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  0 <= b -> 2633170+b < wordModulus ->
  BytesAt (dmem d) (W (1500476+b)) checkerText ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  ReaderInputs b d target base size ip pp sp input pins extra.
Proof.
  intros Call Need Input Pins Match Low High Image Apart.
  destruct (reader_placement b base size ip (List.length input) pp (List.length pins)
    sp Low High Apart)
    as (Code & Dispatch & Mode & Cap & Body & Pin & Total & Intern & Entry & Names & Name &
        Anon & Find & Push & Child & Parent & Word).
  destruct (late_images b _ Image)
    as (TotalI & InternI & EntryI & NamesI & NameI & AnonI & FindI & PushI & ChildI & ParentI & WordI).
  split; [exact Call|]. split; [exact Need|]. split; [exact Input|]. split; [exact Pins|].
  split; [exact (reader_fits b Low High)|].
  split; [exact (code_image b _ Image)|]. split; [exact (mode_image b _ Image)|].
  split; [exact (guard_image b _ Image)|]. split; [exact (store_image b _ Image)|].
  split; [exact Code|]. split; [exact (dispatch_image b _ Image)|]. split; [exact Dispatch|].
  split; [exact (check_mode_image b _ Image)|]. split; [exact Mode|].
  split; [exact (cap_image b _ Image)|]. split; [exact Cap|].
  split; [exact (cap_body_image b _ Image)|]. split; [exact Body|].
  split; [exact (pin_image b _ Image)|]. split; [exact Pin|]. split; [exact Match|].
  split; [exact TotalI|]. split; [exact Total|]. split; [exact InternI|]. split; [exact Intern|].
  split; [exact EntryI|]. split; [exact Entry|]. split; [exact NamesI|]. split; [exact Names|].
  split; [exact NameI|]. split; [exact Name|]. split; [exact AnonI|]. split; [exact Anon|].
  split; [exact FindI|]. split; [exact Find|]. split; [exact PushI|]. split; [exact Push|].
  split; [exact ChildI|]. split; [exact Child|]. split; [exact ParentI|]. split; [exact Parent|].
  exact (conj WordI Word).
Qed.
End X64ReaderInputs.
