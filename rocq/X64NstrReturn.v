(** Actual source result of intern_nstr (0,0,2) on the advanced heap.
    The call passes the slot returned by the first probe and the hash
    computed by the original lit_hash. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLAbiLayout
  AguaLArenaStringInternCode AguaCheckerSourceProgram
  X64RomCommitSource X64InternalNstr X64NstrHash X64NstrFind X64NstrPush.
Import ListNotations X64Words AguaL AguaLAbiLayout AguaLArenaStringInternCode
  X64RomCommitSource X64InternalNstr X64NstrHash X64NstrFind X64NstrPush.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64NstrReturn.
Local Opaque AguaCheckerSourceProgram abiFuelM advancedHeap nstrPushed nstrEq.

Definition afterPush input pins :=
  setLoc (State (nstrPushed input pins)
    (locals (probeDone (advancedHeap input pins)))) 6 (W 0).

Lemma first_push input pins :
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram abiFuelM)
    (stringPushCall "nstr_push" (W 0)) (probeDone (advancedHeap input pins)) =
    Ok (Normal,afterPush input pins).
Proof.
  destruct nstr_fuel as [k Fuel]. rewrite Fuel.
  pose (s := probeDone (advancedHeap input pins)).
  pose proof (invoke_push input pins (Datatypes.S (Datatypes.S k)) (locals s)) as Call.
  change (invoke AguaCheckerSourceProgram
    (exec AguaCheckerSourceProgram (Datatypes.S (Datatypes.S (Datatypes.S k))))
    "nstr_push" [W 0;locals s 0;locals s 1;locals s 2;locals s 3;locals s 7] s =
    Ok ([W 0],State (nstrPushed input pins) (locals s))) in Call.
  fold s. unfold stringPushCall. cbn [step evalArgs evalE bind].
  rewrite Call. reflexivity.
Qed.

Local Opaque stringPushCall.
Theorem nstr_success input pins :
  nstrRun input pins = Ok ([W 67108864],nstrPushed input pins).
Proof.
  rewrite nstr_after_miss. unfold pushTail. cbn [step].
  rewrite first_push. reflexivity.
Qed.
End X64NstrReturn.
Print Assumptions X64NstrReturn.nstr_success.
