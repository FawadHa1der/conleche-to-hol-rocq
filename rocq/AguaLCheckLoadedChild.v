(** The child reader terminates before any call to rom_u64.
    Give both staged results at the actual recursive cursor. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLProgramRun AguaLCheckLoadedIntern
  AguaLCheckLoadedPresize AguaLCheckLoadedNames AguaLCheckLoadedReader
  AguaLCheckLoadedNanonPush AguaLCheckLoadedAnonymous
  AguaCheckerSourcePart045 AguaCheckerSourceProgram
  AguaCheckerInlinedProgram AguaCheckerInlinedData.
Import ListNotations X64Words AguaL AguaLProgramRun AguaLCheckLoadedIntern
  AguaLCheckLoadedPresize AguaLCheckLoadedNames AguaLCheckLoadedReader
  AguaLCheckLoadedNanonPush AguaLCheckLoadedAnonymous.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLCheckLoadedChild.

Lemma reader_original_lookup :
  lookup AguaCheckerSourceProgram "rom_name" = Some AguaCheckerSourceFn1456.
Proof. reflexivity. Qed.

Definition parentOriginal := match body AguaCheckerSourceFn1456 with
  | Seq _ (Seq _ tail) => tail | _ => Skip end.

Lemma original_body :
  body AguaCheckerSourceFn1456 = Seq (Assign 1 (Ld8 244 (Var 0)))
    (Seq (Ite readerTag anonymousBranch Skip) parentOriginal).
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram AguaCheckerInlinedProgram
  presized nanonPushed AguaCheckerInlinedData0001 parentOriginal ld8.

Theorem child_inlined input pins extra k :
  pins = AguaCheckerInlinedData0001 ++ extra ->
  oneName (Datatypes.S (Datatypes.S (Datatypes.S k))) (W 1) (presized input pins) =
  Ok ([W 0; W 2],nanonPushed input pins).
Proof.
  intro Match. rewrite one_name_step, (proj2 (first_two_tags input pins extra Match)).
  cbn [bind]. unfold readBranch. rewrite anonymous_inlined. reflexivity.
Qed.

Local Opaque anonymousBranch X64Words.eqb.
Theorem child_original input pins extra k :
  pins = AguaCheckerInlinedData0001 ++ extra ->
  run AguaCheckerSourceProgram (Datatypes.S (Datatypes.S (Datatypes.S k)))
    "rom_name" [W 1] (presized input pins) = Ok ([W 0; W 2],nanonPushed input pins).
Proof.
  intro Match. rewrite (@run_lookup _ _ _ _ _ _ reader_original_lookup), original_body, exec_unroll.
  cbn [step bind evalE heap].
  change (locals (State (presized input pins) (localsInit [W 1])) 0%nat) with (W 1).
  rewrite (proj2 (first_two_tags input pins extra Match)).
  cbn [bind]. fold (tagged (presized input pins) (W 1) (W 0)).
  assert (Arm : step AguaCheckerSourceProgram
     (exec AguaCheckerSourceProgram (Datatypes.S (Datatypes.S k)))
     anonymousBranch (tagged (presized input pins) (W 1) (W 0)) =
     resume AguaCheckerSourceProgram (Datatypes.S (Datatypes.S k)) [2%nat] afterAnonymous
       (tagged (presized input pins) (W 1) (W 0))
       (Ok ([W 0],nanonPushed input pins))).
  { rewrite <- (anonymous_original input pins k).
    exact (call_resume AguaCheckerSourceProgram (Datatypes.S (Datatypes.S k)) [2%nat]
       "intern_nanon" [] afterAnonymous (tagged (presized input pins) (W 1) (W 0)) [] eq_refl). }
  cbn [step bind readerTag evalC evalE evalCmp].
  change (locals (tagged (presized input pins) (W 1) (W 0)) 1%nat) with (W 0).
  rewrite X64Words.eqb_refl. cbn [step bind]. rewrite Arm, anonymous_tail. reflexivity.
Qed.

End AguaLCheckLoadedChild.
