(** Structural error refinement for the complete compileC definition.
    Short-circuit success excludes the failing second operand; when that
    operand runs, the actual first branch falls through to its compiled code. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64 X64Hoare X64FullFrame X64Ownership X64FullExit AguaL AguaLTemps
  AguaLGen AguaLGenContract AguaLGenFramedErrorContract AguaLCompileCond AguaLCondContract AguaLCondCorrect AguaLCondCompareErrorFrames.
Import ListNotations X64 X64Hoare X64FullFrame X64Ownership X64FullExit AguaLTemps
  AguaLGen AguaLGenFramedErrorContract AguaLCompileCond AguaLCondContract AguaLCondCorrect AguaLCondCompareErrorFrames.
Set Implicit Arguments.
Module AguaLCondErrorFrames.
Definition FramedErrorCorrect c w l condition := forall fn path dst fr pol target k budget d err,
  AguaL.evalC condition l=AguaL.Error err -> Pre c w l d condition dst fr k budget -> Analysis c l ->
  FullExits (compileC c fn (dst::fr) path condition pol target k) "ca_error"%string (AguaLGenContract.allowed dst fr) (regionOf c d condition k) d.
Theorem join_error c w l root a b cut : FramedErrorCorrect c w l a -> FramedErrorCorrect c w l b ->
  forall fn path dst fr pol target k budget d err,
  joinEval cut a b l=AguaL.Error err -> Pre c w l d root dst fr k budget -> Analysis c l ->
  tempsC root=Nat.max (tempsC a) (tempsC b) ->
  FactsC (core c) w l d a -> FactsC (core c) w l d b ->
  SafeC (core c) w l d a (regionOf c d root k) -> SafeC (core c) w l d b (regionOf c d root k) ->
  RegSafeC (core c) a (AguaLGenContract.allowed dst fr) -> RegSafeC (core c) b (AguaLGenContract.allowed dst fr) ->
  LayoutsC (core c) a -> LayoutsC (core c) b ->
  FullExits (joinCode c fn (dst::fr) path a b cut pol target k) "ca_error"%string (AguaLGenContract.allowed dst fr) (regionOf c d root k) d.
Proof.
  intros IHA IHB fn path dst fr pol target k budget d err E P Analysis Temps FA FB SA SB RA RB LA LB.
  assert (ACount : (tempsC a<=tempsC root)%nat) by (rewrite Temps; apply Nat.le_max_l).
  assert (BCount : (tempsC b<=tempsC root)%nat) by (rewrite Temps; apply Nat.le_max_r).
  assert (PA : Pre c w l d a dst fr k budget) by (eapply pre_initial_child; eauto).
  unfold joinEval in E; destruct (AguaL.evalC a l) as [av|error] eqn:EA.
  - cbn [AguaL.bind] in E; assert (Cut : Bool.eqb av cut=false) by (destruct (Bool.eqb av cut); [discriminate|reflexivity]).
    rewrite Cut in E.
    assert (First : forall label,Triple (compileC c fn (dst::fr) (child path 7) a cut label k) (fun t=>t=d)
      (fun t=>FullFrame (AguaLGenContract.allowed dst fr) (regionOf c d a k) d t /\ Keeps d t)).
    { intro label; pose proof (@compileC_correct c w l a fn (child path 7) dst fr cut label k budget d av EA PA) as A.
      rewrite Cut in A; exact (@triple_keeps _ _ _ d eq_refl A). }
    assert (Continue : forall dp,FullFrame (AguaLGenContract.allowed dst fr) (regionOf c d a k) d dp /\ Keeps d dp ->
      FullFrame (AguaLGenContract.allowed dst fr) (regionOf c d root k) d dp /\
      FullExits (compileC c fn (dst::fr) (child path 8) b pol target k) "ca_error"%string (AguaLGenContract.allowed dst fr) (regionOf c d root k) dp).
    { intros dp [F Keep].
      assert (Root : FullFrame (AguaLGenContract.allowed dst fr) (regionOf c d root k) d dp).
      { eapply full_weaken with (A:=AguaLGenContract.allowed dst fr) (B:=regionOf c d a k);
          [auto|unfold regionOf; apply temp_mono; lia|exact F]. }
      split; [exact Root|]. eapply full_exits_weaken with (A:=AguaLGenContract.allowed dst fr) (B:=regionOf c dp b k).
      - auto.
      - unfold regionOf; rewrite (full_regs Root RSP (pre_stack_reg P)); apply temp_mono; lia.
      - eapply IHB; [exact E| |exact Analysis].
      eapply pre_child; [exact P|exact BCount|exact FB|exact SB|exact RB|exact LB|exact Root|exact Keep]. }
    unfold joinCode; destruct (Bool.eqb pol cut).
    + eapply full_exits_prefix; [apply First|exact Continue].
    + eapply full_exits_prefix; [apply First|intros dp H; destruct (Continue dp H) as [F Exit]; split; [exact F|apply full_exits_suffix,Exit]].
  - unfold joinCode; destruct (Bool.eqb pol cut); apply full_exits_suffix.
    all: eapply full_exits_weaken with (A:=AguaLGenContract.allowed dst fr) (B:=regionOf c d a k);
      [auto|unfold regionOf; apply temp_mono; lia|].
    all: eapply IHA; [exact EA|exact PA|exact Analysis].
Qed.
Theorem compileC_error_correct c w l condition : FramedErrorCorrect c w l condition.
Proof.
  induction condition as [op a b|a IHA b IHB|a IHA b IHB|a IHA].
  - intros fn path dst fr pol target k budget d err E P Analysis; eapply compile_compare_error; eauto.
  - intros fn path dst fr pol target k budget d err E P Analysis.
    destruct (pre_facts P) as [FA FB]; destruct (pre_safe P) as [SA SB];
      destruct (pre_registers P) as [RA RB]; destruct (pre_layouts P) as [LA LB].
    assert (Code : compileC c fn (dst::fr) path (AguaL.CAnd a b) pol target k=joinCode c fn (dst::fr) path a b false pol target k)
      by (destruct pol; reflexivity).
    rewrite Code; eapply join_error;
      [exact IHA|exact IHB| |exact P|exact Analysis|reflexivity|exact FA|exact FB|exact SA|exact SB|exact RA|exact RB|exact LA|exact LB].
    unfold joinEval; cbn [AguaL.evalC] in E; destruct (AguaL.evalC a l) as [av|error]; [destruct av|]; exact E.
  - intros fn path dst fr pol target k budget d err E P Analysis.
    destruct (pre_facts P) as [FA FB]; destruct (pre_safe P) as [SA SB];
      destruct (pre_registers P) as [RA RB]; destruct (pre_layouts P) as [LA LB].
    assert (Code : compileC c fn (dst::fr) path (AguaL.COr a b) pol target k=joinCode c fn (dst::fr) path a b true pol target k)
      by (destruct pol; reflexivity).
    rewrite Code; eapply join_error;
      [exact IHA|exact IHB| |exact P|exact Analysis|reflexivity|exact FA|exact FB|exact SA|exact SB|exact RA|exact RB|exact LA|exact LB].
    unfold joinEval; cbn [AguaL.evalC] in E; destruct (AguaL.evalC a l) as [av|error]; [destruct av|]; exact E.
  - intros fn path dst fr pol target k budget d err E P Analysis; cbn [AguaL.evalC] in E.
    destruct (AguaL.evalC a l) as [av|error] eqn:EA; [discriminate|].
    assert (PA : Pre c w l d a dst fr k budget).
    { eapply pre_initial_child; [exact P|reflexivity|exact (pre_facts P)|exact (pre_safe P)|exact (pre_registers P)|exact (pre_layouts P)]. }
    exact (IHA fn (child path 9) dst fr (negb pol) target k budget d error EA PA Analysis).
Qed.
Print Assumptions compileC_error_correct.
End AguaLCondErrorFrames.
