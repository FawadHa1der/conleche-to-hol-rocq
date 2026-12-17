(** The two calls in the inlined string interner. Lookup is on the
    actual inlined program. Its first empty probe and non-growing push
    are covered by the program-parametric bodies proved for this heap. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLProgramRun AguaLCheckModeProgram
  AguaLArenaStringInternCode AguaLArenaStringPushCode
  AguaCheckerInlinedProgram AguaCheckerInlinedPart025 AguaCheckerInlinedPart038
  AguaCheckerSourcePart038 X64RomCommitSource X64InternalNstr
  X64NstrHash X64NstrReads X64NstrFind X64NstrPush AguaLInitialReaderHash.
Import ListNotations X64Words AguaL AguaLProgramRun AguaLCheckModeProgram
  AguaLArenaStringInternCode AguaLArenaStringPushCode
  X64RomCommitSource X64InternalNstr X64NstrHash X64NstrReads X64NstrFind X64NstrPush
  AguaLInitialReaderHash.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInitialReaderIntern.

Lemma find_inline : lookup AguaCheckerInlinedProgram "nstr_find" = Some findDecl.
Proof.
  change (lookup AguaCheckerInlinedProgram "nstr_find" = Some AguaCheckerInlinedFn1220).
  reflexivity.
Qed.
Lemma push_inline : lookup AguaCheckerInlinedProgram "nstr_push" = Some completeStringPush.
Proof.
  rewrite <- push_definition.
  change (lookup AguaCheckerInlinedProgram "nstr_push" = Some AguaCheckerInlinedFn1222).
  reflexivity.
Qed.

Local Opaque AguaCheckerInlinedProgram advancedHeap nstrEq.
Lemma inline_find input pins k loc :
  let m := advancedHeap input pins in
  invoke AguaCheckerInlinedProgram (exec AguaCheckerInlinedProgram (Datatypes.S k))
    "nstr_find" probeArgs (State m loc) = Ok (miss,State m loc).
Proof.
  cbn zeta. unfold invoke. rewrite find_inline, exec_unroll.
  cbn [heap]. fold (probeStart (advancedHeap input pins)).
  rewrite probe_body. reflexivity.
Qed.

Lemma inline_push input pins k loc :
  let m := advancedHeap input pins in
  invoke AguaCheckerInlinedProgram (exec AguaCheckerInlinedProgram (Datatypes.S k))
    "nstr_push" pushArgs (State m loc) =
    Ok ([W 0],State (nstrPushed input pins) loc).
Proof.
  cbn zeta. unfold invoke. rewrite push_inline, exec_unroll.
  cbn [body completeStringPush exactStringPush heap].
  fold (pushStart (advancedHeap input pins)).
  rewrite push_body. reflexivity.
Qed.

Definition missed m := setLocs (hashed m) [5%nat;6%nat;7%nat;8%nat] miss.
Definition appended input pins :=
  setLoc (State (nstrPushed input pins) (locals (missed (advancedHeap input pins)))) 6 (W 0).

Local Opaque nstrPushed.
Lemma find_step input pins k :
  let m := advancedHeap input pins in
  step AguaCheckerInlinedProgram (exec AguaCheckerInlinedProgram (Datatypes.S k))
    (stringFindCall "nstr_find" (W 0)) (hashed m) = Ok (Normal,missed m).
Proof.
  intro m. pose proof (inline_find input pins k (locals (hashed m))) as Call.
  change (invoke AguaCheckerInlinedProgram (exec AguaCheckerInlinedProgram (Datatypes.S k))
    "nstr_find" [W 0;locals (hashed m) 0;locals (hashed m) 1;locals (hashed m) 2;
      locals (hashed m) 3] (hashed m) = Ok (miss,hashed m)) in Call.
  unfold stringFindCall. cbn [step evalArgs evalE bind]. rewrite Call. reflexivity.
Qed.

Lemma push_step input pins k :
  step AguaCheckerInlinedProgram (exec AguaCheckerInlinedProgram (Datatypes.S k))
    (stringPushCall "nstr_push" (W 0)) (missed (advancedHeap input pins)) =
    Ok (Normal,appended input pins).
Proof.
  pose (s := missed (advancedHeap input pins)).
  pose proof (inline_push input pins k (locals s)) as Call.
  change (invoke AguaCheckerInlinedProgram (exec AguaCheckerInlinedProgram (Datatypes.S k))
    "nstr_push" [W 0;locals s 0;locals s 1;locals s 2;locals s 3;locals s 7] s =
    Ok ([W 0],State (nstrPushed input pins) (locals s))) in Call.
  fold s. unfold stringPushCall. cbn [step evalArgs evalE bind]. rewrite Call. reflexivity.
Qed.

Lemma closed input pins :
  evalC stringOpen (missed (advancedHeap input pins)) = Ok false.
Proof.
  change (bind (ld64 (advancedHeap input pins) (tier0 1) (W 1))
    (fun a => Ok (evalCmp Ne a (W 0))) = Ok false).
  rewrite scratch_closed. reflexivity.
Qed.
Lemma miss_step p k m :
  step p k (stringHit (W 67108864)) (missed m) = Ok (Normal,missed m).
Proof. reflexivity. Qed.

Local Opaque stringFindCall stringPushCall stringScratch stringOpen stringHit.
Lemma tail_step input pins k :
  step AguaCheckerInlinedProgram (exec AguaCheckerInlinedProgram (Datatypes.S k))
    nstrTail (hashed (advancedHeap input pins)) =
    Ok (Returned [W 67108864],appended input pins).
Proof.
  unfold nstrTail, stringInternTail. cbn [step].
  rewrite (find_step input pins k). cbn [bind step].
  rewrite miss_step. cbn [bind step]. rewrite closed. cbn [bind step].
  rewrite push_step. reflexivity.
Qed.

Local Opaque hashPrefix nstrTail.
Theorem intern_inlined input pins k :
  run AguaCheckerInlinedProgram (Datatypes.S (Datatypes.S (Datatypes.S k)))
    "intern_nstr" nstrArgs (advancedHeap input pins) =
    Ok ([W 67108864],nstrPushed input pins).
Proof.
  rewrite (@run_lookup _ _ _ _ _ _ nstr_lookup), hash_shape, exec_unroll.
  cbn [step]. rewrite generated_hash. cbn [bind]. rewrite tail_step. reflexivity.
Qed.

End AguaLInitialReaderIntern.
