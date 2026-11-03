(** Hoare contracts for the real R14 decrement and carry branch used by
    compileS calls and loops. These expose the exact fixed-width counter,
    including the zero-counter jump to ca_exhausted. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64RegFrame X64ExitHoare
  AguaLCompilerFuel AguaLCompileValues.
Import ListNotations X64Words X64 X64Hoare X64RegFrame X64ExitHoare AguaLCompilerFuel AguaLCompileValues.
Set Implicit Arguments.
Module AguaLFuelCommand.
Lemma burned_regFrame d : RegFrame (oneReg R14) d (burned d).
Proof. constructor; [intros r R; apply burned_frame,R|apply burned_memory|apply burned_zmms]. Qed.
Theorem burnFuel_positive d : (0<U (regs d R14))%Z ->
  Triple AguaLCompileValues.burnFuel (fun t=>t=d) (fun t=>t=burned d).
Proof.
  intros Positive p h k t K Code Same N; subst t; eapply burnFuel_correct; [exact Code|].
  assert (NotZero : Z.eqb (U (regs d R14)) 0=false) by (apply Z.eqb_neq; lia).
  rewrite NotZero; specialize (N (burned d) eq_refl); cbn [AguaLCompileValues.burnFuel List.length] in N.
  replace (k+2)%nat with (Datatypes.S (Datatypes.S k)) in N by lia; exact N.
Qed.
Theorem burnFuel_zero d : U (regs d R14)=0%Z ->
  Exits AguaLCompileValues.burnFuel "ca_exhausted"%string (fun t=>t=d).
Proof.
  intros Zero p h k t K Code Same N; subst t; eapply burnFuel_correct; [exact Code|].
  rewrite Zero; cbn [Z.eqb]; apply N,I.
Qed.
Print Assumptions burnFuel_positive.
Print Assumptions burnFuel_zero.
End AguaLFuelCommand.
