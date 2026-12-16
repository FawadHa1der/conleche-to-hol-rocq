(** Successful source installation certifies the raw width. The matched
    basis case needs no agreement about which basis was recognized. Only
    check_block itself, at its observed guarded arguments, remains. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import Syntax SourceInstallSkel CachedInstallDriver SourceRecordInstall
  X64Words X64CompilerBin AguaL AguaCheckerSourceProgram AguaLPendingChoice
  AguaLPendingInstallFrame AguaLPendingBasisCount AguaLPendingSourceWidth
  AguaLPendingMachineStep AguaLPendingIndBranch AguaLPendingIndCount AguaLPendingIndSource
  AguaLPendingSourceRank AguaLPendingWidths.
Import ListNotations X64Words X64CompilerBin AguaL AguaLPendingChoice AguaLPendingInstallFrame
  AguaLPendingBasisCount AguaLPendingSourceWidth AguaLPendingMachineStep AguaLPendingIndBranch.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingIndWidth.
Local Opaque AguaCheckerSourceProgram exec invoke run W U add mul ld64.

Definition General base i (infos : list ConstantInfo) params v :=
  forall k before blocks packed p shape site replies final,
    Live base before ->
    run AguaCheckerSourceProgram (Datatypes.S k) "ind_block_to_erec"
      [W (Z.of_nat i)] before = Ok (blocks,packed) ->
    Live base packed ->
    U (hd (W 0) (tl blocks)) = Z.of_nat (List.length infos) ->
    ld64 packed (tier0 67) (add (W 5) (mul (W 8) (W (Z.of_nat i)))) = Ok p ->
    U p = Z.of_nat params ->
    Reached k (hd (W 0) blocks) (hd (W 0) (tl blocks)) p packed shape site ->
    run AguaCheckerSourceProgram k "check_block"
      [v;hd (W 0) blocks;hd (W 0) (tl blocks);shape] site = Ok (replies,final) ->
    U (hd (W 0) replies) = U v + U (hd (W 0) (tl blocks)).

Theorem raw base i infos params v :
  ContextAt base i (DeclInd infos params) -> ROM base ->
  General base i infos params v ->
  forall fuel s values t, Live base (heap s) ->
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
      "check_decl" [W (Z.of_nat i);v] s = Ok (values,t) ->
    U (hd (W 0) values) = U v + Z.of_nat (List.length infos).
Proof.
  intros Source [tail Pins] Other fuel s values t First Run.
  destruct (AguaLPendingIndCount.dispatch _ _ _ _ _ _ _ _ _ Source First Run) as
    (depth & blocks & packed & p & answers & final & Copy & Kept & Count & Load &
     Param & Check & Result).
  assert (Current : ROM packed).
  { exists tail. exact (eq_trans (proj1 (proj2 Kept)) Pins). }
  destruct (branches _ _ _ _ _ _ _ _ Current Check) as
    (k & Equal & [[Pin Increment]|(shape & site & replies & last & Path & Call & Read)]).
  - rewrite Result, Increment, Count. reflexivity.
  - subst depth. rewrite Result, Read, <- Count.
    exact (Other k (heap s) blocks packed p shape site replies last
      First Copy Kept Count Load Param Path Call).
Qed.

Theorem exceptional base i infos params v mode fuel pins ds start p :
  ContextAt base i (DeclInd infos params) -> ROM base ->
  CachedInstallDriver.install (SourceRecordInstall.immediate mode fuel pins) ds start = inr p ->
  nth_error ds i = Some (DeclInd infos params) ->
  General base i infos params v ->
  Exceptional base i (DeclInd infos params) v.
Proof.
  intros Source Pins Done At Other depth s values t First Run.
  pose proof (AguaLPendingIndSource.installed mode fuel pins ds start p infos params
    Done (nth_error_In _ _ At)) as Width.
  rewrite predicted, Width. exact (raw _ _ _ _ _ Source Pins Other _ _ _ _ First Run).
Qed.

Definition Blocks base ds :=
  forall i block np v, nth_error ds i = Some (DeclInd block np) ->
    ContextAt base i (DeclInd block np) ->
    U v = Z.of_nat (AguaLPendingSourceRank.rank ds i) ->
    General base i block np v.

Theorem inductives base ds mode fuel pins start p :
  ROM base ->
  CachedInstallDriver.install (SourceRecordInstall.immediate mode fuel pins) ds start = inr p ->
  Blocks base ds -> AguaLPendingWidths.Inductives base ds.
Proof.
  intros Pins Run All i block np v Here Source Before.
  exact (exceptional base i block np v mode fuel pins ds start p Source Pins Run Here
    (All _ _ _ _ Here Source Before)).
Qed.

End AguaLPendingIndWidth.
Print Assumptions AguaLPendingIndWidth.raw AguaLPendingIndWidth.exceptional
  AguaLPendingIndWidth.inductives.
