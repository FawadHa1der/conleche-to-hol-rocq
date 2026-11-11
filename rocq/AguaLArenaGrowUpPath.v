(** The actual upward sweep probe yields a nonwrapping live path, including
    the exact stopping position. No search or path certificate is assumed. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaProbe AguaLArenaGrowthValues
  AguaLArenaGrowUpModel AguaLArenaGrowUpStop AguaLArenaReinsertProbePath.
Import X64Words AguaL AguaLArenaSlots AguaLArenaProbe AguaLArenaGrowthValues
  AguaLArenaGrowUpModel AguaLArenaGrowUpStop AguaLArenaReinsertProbePath.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowUpPath.
Local Opaque U W add mul.
Theorem probe_next_nowrap n j : U j+1<U n -> probeNext n j=add j (W 1).
Proof.
  intro Next; assert (Inside:U j<U n) by lia.
  unfold probeNext; rewrite (probe_counter_next n j Inside),(proj2 (Z.ltb_lt _ _) Next).
  apply U_injective; rewrite mul_unsigned,one_unsigned,Z.mul_1_r,Z.mod_small; [reflexivity|apply U_range].
Qed.
Theorem walk_nowrap n j distance : U j+Z.of_nat distance<U n -> U (walk n j distance)=U j+Z.of_nat distance.
Proof.
  induction distance as [|distance IH]; intro Bound; [cbn [walk]; lia|].
  rewrite Nat2Z.inj_succ in Bound |- *; cbn [walk].
  assert (Earlier:U j+Z.of_nat distance<U n) by lia.
  rewrite probe_next_nowrap by (rewrite IH by exact Earlier; lia).
  rewrite probe_counter_next with (n:=n); [rewrite IH by exact Earlier; lia|rewrite IH by exact Earlier; lia].
Qed.
Theorem up_fuel_path fuel m a ob n bt j : U j<U n -> exists distance,
  U j+Z.of_nat distance<U n /\ upFuel fuel m a ob n bt j=walk n j distance /\
  forall e,(e<distance)%nat -> LiveU bt (upRead m a ob (walk n j e)).
Proof.
  revert j; induction fuel as [|fuel IH]; intros j Inside.
  - exists 0%nat; split; [lia|split; [reflexivity|intros; lia]].
  - cbn [upFuel]; destruct (upContinue bt n (upRead m a ob j) j) eqn:Continue.
    + destruct (IH (add j (W 1)) (up_continue_next bt n _ j Continue)) as [distance [Bound [At Path]]].
      assert (Next:probeNext n j=add j (W 1)).
      { apply probe_next_nowrap; pose proof (up_continue_next bt n _ j Continue);
          rewrite (probe_counter_next n j Inside) in H; exact H. }
      exists (Datatypes.S distance); split.
      * rewrite (probe_counter_next n j Inside) in Bound; rewrite Nat2Z.inj_succ; lia.
      * split; [rewrite <-walk_next,Next; exact At|].
        intros [|e] Before.
        -- unfold upContinue in Continue; rewrite !andb_true_iff,!Z.ltb_lt in Continue; destruct Continue as [Live [Small More]]; exact (conj Live Small).
        -- rewrite <-walk_next,Next; apply Path; lia.
    + exists 0%nat; split; [lia|split; [reflexivity|intros; lia]].
Qed.
Theorem up_probe_path m a ob n bt j : U j<U n -> exists distance,
  U j+Z.of_nat distance<U n /\ upProbe m a ob n bt j=walk n j distance /\
  (forall e,(e<distance)%nat -> LiveU bt (upRead m a ob (walk n j e))) /\
  upContinue bt n (upRead m a ob (upProbe m a ob n bt j)) (upProbe m a ob n bt j)=false.
Proof.
  intro Inside; destruct (up_fuel_path (Z.to_nat (U n-U j)) m a ob n bt j Inside) as [distance [Bound [At Path]]].
  exists distance; split; [exact Bound|]; split; [exact At|]; split; [exact Path|apply up_probe_stopped; exact Inside].
Qed.
Print Assumptions up_probe_path.
End AguaLArenaGrowUpPath.
