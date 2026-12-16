(** Reconnect the decoder proofs to the ordered fold. Only entries
    which actually take the named ROM branch require pool support.
    The first entry already has it from intern_all_pins. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLErecCiWrites
  AguaLInstallFoldOrdered AguaLPendingGraphState AguaLPendingGraphFold
  AguaLPendingGraphStep AguaLPendingGraphReductions AguaLPendingGraphBefore
  AguaLPendingPinGuard AguaLPendingPinResources AguaLPendingRomInstall
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLErecCiWrites AguaLInstallFoldOrdered
  AguaLPendingGraphState AguaLPendingPinGuard AguaLPendingPinResources.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingRomFold.
Local Notation P := AguaCheckerSourceProgram.
Module D := AguaLPendingGraphReductions.
Local Opaque AguaCheckerSourceProgram invoke exec W U.

Definition GuardPool fuel i m :=
  forall k t, fuel = Datatypes.S k -> declWord m i 1 = W 6 ->
    declWord m i 5 = W 2 -> Named k i m t -> Resources m.

Definition RequiredStep x fuel i v s :=
  forall k guardStart checked middle actionStart,
    fuel = Datatypes.S k -> heap guardStart = heap s ->
    invoke P (exec P k) "and_pin_ok" [i] guardStart = Ok (checked,middle) ->
    hd (W 0) checked <> W 0 -> heap actionStart = heap middle ->
    GuardPool k i (heap guardStart) /\
    forall y, Observed y (heap actionStart) -> Closed y -> Grows x y ->
      D.Sites y k i v actionStart.

Lemma step x fuel i v s :
  RequiredStep x fuel i v s -> AguaLPendingGraphStep.Step x fuel i v s.
Proof.
  intros Rules k guardStart checked middle actionStart Depth First Guard Passed Init.
  destruct (Rules _ _ _ _ _ Depth First Guard Passed Init) as [Pool Body].
  split.
  - intros j t Fuel Tag Kind Case Before Off.
    exact (proj2 (AguaLPendingRomInstall.named x j i (heap guardStart) t
      (Pool j t Fuel Tag Kind Case) Case Before Off)).
  - intros y Obs Off Grow. exact (D.effects _ _ _ _ _ (Body y Obs Off Grow)).
Qed.

Definition Required x lo hi acc initial :=
  forall i v fuel start values next,
    lo <= i < hi ->
    Ordered P "install_decl_step" lo i acc initial v (heap start) ->
    invoke P (exec P fuel) "install_decl_step" [W (Z.of_nat i);v] start = Ok (values,next) ->
    forall y, Observed y (heap start) -> Closed y -> Grows x y ->
      forall k guardStart checked middle actionStart,
        fuel = Datatypes.S k -> heap guardStart = heap start ->
        invoke P (exec P k) "and_pin_ok" [W (Z.of_nat i)] guardStart = Ok (checked,middle) ->
        hd (W 0) checked <> W 0 -> heap actionStart = heap middle ->
        (lo < i -> GuardPool k (W (Z.of_nat i)) (heap guardStart)) /\
        forall z, Observed z (heap actionStart) -> Closed z -> Grows y z ->
          D.Sites z k (W (Z.of_nat i)) v actionStart.

Lemma first_prefix lo acc initial v m :
  Ordered P "install_decl_step" lo lo acc initial v m -> m = initial.
Proof.
  intro Prefix. inversion Prefix; subst; [reflexivity|lia].
Qed.

Theorem steps x lo hi acc initial : Resources initial ->
  Required x lo hi acc initial -> AguaLPendingGraphFold.Steps x lo hi acc initial.
Proof.
  intros Initial Rules i v fuel start values next Range Prefix Call y Seen Shut More.
  apply step. intros k guardStart checked middle actionStart Depth First Guard Passed Init.
  destruct (Rules _ _ _ _ _ _ Range Prefix Call y Seen Shut More
    _ _ _ _ _ Depth First Guard Passed Init) as [Pool Body].
  split; [|exact Body].
  destruct (Nat.eq_dec i lo) as [Same|Later].
  - subst i. intros j t _ _ _ _. rewrite First,(first_prefix _ _ _ _ _ Prefix). exact Initial.
  - apply Pool. lia.
Qed.

Theorem install lo hi acc m result final :
  Ordered P "install_decl_step" lo hi acc m result final ->
  forall x, Observed x m -> Closed x -> Resources m -> Required x lo hi acc m -> Grown x final.
Proof.
  intros Calls x Before Off Live Work.
  exact (AguaLPendingGraphFold.install _ _ _ _ _ _ Calls x Before Off (steps _ _ _ _ _ Live Work)).
Qed.

End AguaLPendingRomFold.
Print Assumptions AguaLPendingRomFold.step AguaLPendingRomFold.steps AguaLPendingRomFold.install.
