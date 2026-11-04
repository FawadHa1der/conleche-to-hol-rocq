(** ROM source-error propagation through the exact optimized index generator
    and immediate length guard; omitted checks are discharged by safeIdx. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64RegFrame X64RegisterExit AguaL AguaLErrorFacts AguaLExprFacts
  AguaLGen AguaLGenContract AguaLGenCorrect AguaLGenFramedErrorContract AguaLGenAnalysisRules AguaLGenGuardFrames.
Import ListNotations X64Words X64 X64RegFrame X64RegisterExit AguaLErrorFacts AguaLExprFacts
  AguaLGen AguaLGenContract AguaLGenCorrect AguaLGenFramedErrorContract AguaLGenAnalysisRules AguaLGenGuardFrames.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLGenRomErrorFrames.
Theorem gen_rom_error c w l xs i : FramedErrorCorrect c w l i -> FramedErrorCorrect c w l (AguaL.Ldc xs i).
Proof.
  intros IH dst fr d code err G E P L Analysis.
  destruct (pre_source P) as [FI [Fit Bytes]]; pose proof (pre_registers P) as SI.
  cbn [gen] in G; destruct (gen c i dst fr) as [ci|] eqn:GI; [|discriminate].
  cbn [option_map] in G; inversion G; subst code.
  assert (PI : Pre c w l d i dst fr) by (exact (pre_initial_child i P FI SI)).
  cbn [AguaL.evalE] in E; destruct (AguaL.evalE i l) as [j|error] eqn:EI.
  - assert (Bad : Z.of_nat (List.length xs)<=U j) by (eapply rom_error; exact E).
    assert (Checked : checkRom c i (List.length xs)=true).
    { destruct (checkRom c i (List.length xs)) eqn:C; [reflexivity|].
      pose proof (@analysis_rom c l i (List.length xs) j Analysis C EI); lia. }
    rewrite Checked; eapply reg_exits_prefix; [exact (@gen_correct c w l i L dst fr d j ci GI EI PI)|].
    intros di V; split; [exact (rv_frame V)|]. apply reg_exits_suffix; apply checkImm_exits; [exact Fit|rewrite (rv_value V); exact Bad].
  - apply reg_exits_suffix; eapply IH; [exact GI|exact EI|exact PI|exact L|exact Analysis].
Qed.
Print Assumptions gen_rom_error.
End AguaLGenRomErrorFrames.
