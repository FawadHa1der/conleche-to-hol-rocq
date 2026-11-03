(** Structural successful-evaluation refinement for all compileC conditions,
    including short-circuit branches and actual local-label destinations. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Frames X64FullFrame X64Ownership X64BranchHoare
  X64BranchOwnership X64ShortCircuit AguaL AguaLTemps AguaLCompileExpr AguaLGen AguaLGenContract
  AguaLCompileCond AguaLCondContract AguaLCondCompare.
Import ListNotations X64Words X64 X64Frames X64FullFrame X64Ownership X64BranchHoare
  X64BranchOwnership X64ShortCircuit AguaLTemps AguaLCompileExpr AguaLGen
  AguaLCompileCond AguaLCondContract AguaLCondCompare.
Set Implicit Arguments.
Module AguaLCondCorrect.
Definition Correct c w l condition := forall fn path dst fr pol target k budget d value,
  AguaL.evalC condition l=AguaL.Ok value -> Pre c w l d condition dst fr k budget ->
  BranchTriple (compileC c fn (dst::fr) path condition pol target k) target (Bool.eqb value pol)
    (fun t=>t=d) (fun t=>FullFrame (AguaLGenContract.allowed dst fr) (regionOf c d condition k) d t).
Definition joinEval cut a b l := AguaL.bind (AguaL.evalC a l)
  (fun x=>if Bool.eqb x cut then AguaL.Ok cut else AguaL.evalC b l).
Definition joinCode c fn pool path a b cut pol target k := if Bool.eqb pol cut then
  compileC c fn pool (child path 7) a cut target k++compileC c fn pool (child path 8) b pol target k
  else compileC c fn pool (child path 7) a cut (localLabel fn path "S"%string) k++
    compileC c fn pool (child path 8) b pol target k++[X64Parse.Label (localLabel fn path "S"%string)].
Theorem join_correct c w l root a b cut : Correct c w l a -> Correct c w l b ->
  forall fn path dst fr pol target k budget d value,
  joinEval cut a b l=AguaL.Ok value -> Pre c w l d root dst fr k budget ->
  tempsC root=Nat.max (tempsC a) (tempsC b) ->
  FactsC (core c) w l d a -> FactsC (core c) w l d b ->
  SafeC (core c) w l d a (regionOf c d root k) -> SafeC (core c) w l d b (regionOf c d root k) ->
  RegSafeC (core c) a (AguaLGenContract.allowed dst fr) -> RegSafeC (core c) b (AguaLGenContract.allowed dst fr) ->
  LayoutsC (core c) a -> LayoutsC (core c) b ->
  BranchTriple (joinCode c fn (dst::fr) path a b cut pol target k) target (Bool.eqb value pol)
    (fun t=>t=d) (fun t=>FullFrame (AguaLGenContract.allowed dst fr) (regionOf c d root k) d t).
Proof.
  intros IHA IHB fn path dst fr pol target k budget d value E P Temps FA FB SA SB RA RB LA LB.
  unfold joinEval in E; destruct (AguaL.evalC a l) as [av|err] eqn:EA; [|discriminate].
  cbn [AguaL.bind] in E.
  assert (Early : Bool.eqb av cut=true -> value=cut).
  { intro H; rewrite H in E; inversion E; reflexivity. }
  assert (ACount : (tempsC a<=tempsC root)%nat) by (rewrite Temps; apply Nat.le_max_l).
  assert (BCount : (tempsC b<=tempsC root)%nat) by (rewrite Temps; apply Nat.le_max_r).
  assert (PA : Pre c w l d a dst fr k budget) by (eapply pre_initial_child; eauto).
  assert (AFoot : forall q,regionOf c d a k q -> regionOf c d root k q).
  { unfold regionOf; apply temp_mono; lia. }
  assert (Continue : forall dp,FullFrame (AguaLGenContract.allowed dst fr) (regionOf c d a k) d dp /\ Keeps d dp ->
    if Bool.eqb av cut then FullFrame (AguaLGenContract.allowed dst fr) (regionOf c d root k) d dp
    else BranchTriple (compileC c fn (dst::fr) (child path 8) b pol target k) target (Bool.eqb value pol)
      (fun t=>t=dp) (fun t=>FullFrame (AguaLGenContract.allowed dst fr) (regionOf c d root k) d t)).
  { intros dp [FP KP].
    assert (RootP : FullFrame (AguaLGenContract.allowed dst fr) (regionOf c d root k) d dp)
      by (eapply full_weaken with (A:=AguaLGenContract.allowed dst fr); [auto|exact AFoot|exact FP]).
    destruct (Bool.eqb av cut) eqn:Cut; [exact RootP|].
    assert (PB : Pre c w l dp b dst fr k budget).
    { eapply pre_child; [exact P|exact BCount|exact FB|exact SB|exact RB|exact LB|exact RootP|exact KP]. }
    pose proof (IHB fn (child path 8) dst fr pol target k budget dp value E PB) as B.
    eapply branch_weaken; [intros t Same; exact Same| |exact B].
    intros out FQ; eapply full_trans_same; [exact RootP|].
    eapply full_weaken with (A:=AguaLGenContract.allowed dst fr) (B:=regionOf c dp b k); [auto| |exact FQ].
    unfold regionOf; rewrite (full_regs RootP RSP (pre_stack_reg P)); apply temp_mono; lia. }
  assert (First : forall label,BranchTriple (compileC c fn (dst::fr) (child path 7) a cut label k) label
    (Bool.eqb av cut) (fun t=>t=d)
    (fun t=>FullFrame (AguaLGenContract.allowed dst fr) (regionOf c d a k) d t /\ Keeps d t)).
  { intro label; eapply branch_keeps with (P:=fun t=>t=d); [reflexivity|exact (IHA fn (child path 7) dst fr cut label k budget d av EA PA)]. }
  unfold joinCode; destruct (Bool.eqb pol cut) eqn:Pol.
  - assert (Take : orb (Bool.eqb av cut) (Bool.eqb value pol)=Bool.eqb value pol).
    { destruct av,cut,pol,value; cbn in *; intuition congruence. }
    rewrite <-Take; eapply branch_chain; [apply First|exact Continue].
  - assert (Take : andb (negb (Bool.eqb av cut)) (Bool.eqb value pol)=Bool.eqb value pol).
    { destruct av,cut,pol,value; cbn in *; intuition congruence. }
    rewrite <-Take; eapply branch_skip; [apply First|exact Continue].
Qed.
Theorem compileC_correct c w l condition : Correct c w l condition.
Proof.
  induction condition as [op a b|a IHA b IHB|a IHA b IHB|a IHA].
  - intros fn path dst fr pol target k budget d value E P; cbn [AguaL.evalC] in E.
    destruct (AguaL.evalE a l) as [va|err] eqn:EA; [|discriminate].
    destruct (AguaL.evalE b l) as [vb|err] eqn:EB; [|discriminate].
    cbn [AguaL.bind] in E; inversion E; subst value.
    eapply compile_compare_correct; [exact EA|exact EB|exact (compare_expr_pre P)|exact (compare_gen_pre P)|exact (pre_scratch P)].
  - intros fn path dst fr pol target k budget d value E P.
    destruct (pre_facts P) as [FA FB]; destruct (pre_safe P) as [SA SB];
      destruct (pre_registers P) as [RA RB]; destruct (pre_layouts P) as [LA LB].
    assert (Code : compileC c fn (dst::fr) path (AguaL.CAnd a b) pol target k=joinCode c fn (dst::fr) path a b false pol target k)
      by (destruct pol; reflexivity).
    rewrite Code; eapply join_correct; [exact IHA|exact IHB| |exact P|reflexivity|exact FA|exact FB|exact SA|exact SB|exact RA|exact RB|exact LA|exact LB].
    unfold joinEval; cbn [AguaL.evalC] in E; destruct (AguaL.evalC a l) as [av|err]; [destruct av|]; exact E.
  - intros fn path dst fr pol target k budget d value E P.
    destruct (pre_facts P) as [FA FB]; destruct (pre_safe P) as [SA SB];
      destruct (pre_registers P) as [RA RB]; destruct (pre_layouts P) as [LA LB].
    assert (Code : compileC c fn (dst::fr) path (AguaL.COr a b) pol target k=joinCode c fn (dst::fr) path a b true pol target k)
      by (destruct pol; reflexivity).
    rewrite Code; eapply join_correct; [exact IHA|exact IHB| |exact P|reflexivity|exact FA|exact FB|exact SA|exact SB|exact RA|exact RB|exact LA|exact LB].
    unfold joinEval; cbn [AguaL.evalC] in E; destruct (AguaL.evalC a l) as [av|err]; [destruct av|]; exact E.
  - intros fn path dst fr pol target k budget d value E P; cbn [AguaL.evalC] in E.
    destruct (AguaL.evalC a l) as [av|err] eqn:EA; [|discriminate].
    cbn [AguaL.mapResult AguaL.bind] in E; inversion E; subst value.
    assert (PA : Pre c w l d a dst fr k budget).
    { eapply pre_initial_child; [exact P|reflexivity|exact (pre_facts P)|exact (pre_safe P)|exact (pre_registers P)|exact (pre_layouts P)]. }
    replace (Bool.eqb (negb av) pol) with (Bool.eqb av (negb pol)) by (destruct av,pol; reflexivity).
    exact (IHA fn (child path 9) dst fr (negb pol) target k budget d av EA PA).
Qed.
Print Assumptions compileC_correct.
End AguaLCondCorrect.
