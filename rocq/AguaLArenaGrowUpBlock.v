(** Original kupL, including its first checked load, refines the upward
    model and returns an actually stopped, nonwrapping cursor. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLArenaGrowUpCode AguaLArenaGrowUpModel
  AguaLArenaGrowUpStep AguaLArenaGrowUpLoop AguaLArenaGrowUpStop.
Import X64Words AguaL AguaLArenaGrowUpCode AguaLArenaGrowUpModel
  AguaLArenaGrowUpStep AguaLArenaGrowUpLoop AguaLArenaGrowUpStop.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowUpBlock.
Theorem up_block_success p fuel sa s r t : U (locals s 12)<U (locals s 1) ->
  step p (exec p fuel) (upBlock sa) s=Ok (r,t) ->
  r=Normal /\ heap t=heap s /\
  (forall j,j<>7%nat -> j<>12%nat -> locals t j=locals s j) /\
  locals t 12=upProbeAt sa s /\ UpLoaded sa t /\
  U (locals s 12)<=U (locals t 12)<U (locals s 1) /\
  upContinue (locals t 14) (locals t 1) (locals t 7) (locals t 12)=false.
Proof.
  intros Bound Run; cbn [upBlock step] in Run.
  destruct (step p (exec p fuel) (upLoad sa) s) as [[signal mid]|err] eqn:Load;
    cbn [bind] in Run; [|discriminate].
  destruct (up_load_success p (exec p fuel) sa s signal mid Load) as [Signal State]; subst signal mid.
  change (exec p (Datatypes.S fuel) (upLoop sa) (upLoadState sa s)=Ok (r,t)) in Run.
  destruct (up_loop_success p (Datatypes.S fuel) sa (upLoadState sa s) r t Bound eq_refl Run)
    as [Signal [Heap [Frame [Probe Loaded]]]].
  change (heap t=heap s) in Heap; change (locals t 12=upProbeAt sa s) in Probe.
  assert (Others:forall j,j<>7%nat -> j<>12%nat -> locals t j=locals s j).
  { intros j Seven Twelve; rewrite Frame by assumption; cbn [upLoadState setLoc locals].
    rewrite (proj2 (Nat.eqb_neq j 7) Seven); reflexivity. }
  split; [exact Signal|]; split; [exact Heap|]; split; [exact Others|]; split; [exact Probe|]; split; [exact Loaded|]; split.
  - rewrite Probe; apply up_probe_bound; exact Bound.
  - rewrite Loaded; unfold upRead; rewrite Heap,Probe,Others,Others,Others,Others by discriminate.
    apply up_probe_stopped; exact Bound.
Qed.
Print Assumptions up_block_success.
End AguaLArenaGrowUpBlock.
