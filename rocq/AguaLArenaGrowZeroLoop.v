(** The successful finite kzeroLs loop executes exactly the unsigned initial
    count of eight-word clearing blocks.  Its bound checks remain in exec. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowZeroCode AguaLArenaGrowZeroStep.
Import ListNotations X64Words AguaL AguaLArenaSlots AguaLArenaGrowZeroCode AguaLArenaGrowZeroStep.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowZeroLoop.
Local Opaque U W.
Fixpoint zeroIterations sa n s := match n with
| O=>s | Datatypes.S k=>zeroIterations sa k (growZeroStep sa s) end.

Lemma decrement_count e : U e<>0 ->
  Z.to_nat (U e)=Datatypes.S (Z.to_nat (U (sub e (W 1)))).
Proof.
  intro Nonzero; pose proof (U_range e) as Range.
  assert (Value:U (sub e (W 1))=U e-1).
  { rewrite sub_unsigned,one_unsigned,Z.mod_small; lia. }
  rewrite Value; rewrite <- Z2Nat.inj_succ by lia; f_equal; lia.
Qed.

Theorem grow_zero_loop p fuel sa s r t :
  exec p fuel (growZeroLoop sa) s=Ok (r,t) ->
  r=Normal /\ t=zeroIterations sa (Z.to_nat (U (locals s 8))) s.
Proof.
  revert s r t; induction fuel as [|fuel IH]; intros s r t Run; [discriminate|].
  change (step p (exec p fuel) (growZeroLoop sa) s=Ok (r,t)) in Run.
  unfold growZeroLoop in Run; cbn [step evalC evalE evalCmp bind] in Run.
  unfold eqb in Run; rewrite zero_unsigned in Run.
  destruct (U (locals s 8)=?0) eqn:Guard; cbn [bind] in Run.
  - apply Z.eqb_eq in Guard; inversion Run; subst r t.
    rewrite Guard; split; reflexivity.
  - apply Z.eqb_neq in Guard.
    destruct (step p (exec p fuel) (growZeroBody sa) s) as [[signal mid]|err] eqn:Body;
      cbn [bind] in Run; [|discriminate].
    destruct (grow_zero_step p (exec p fuel) sa s signal mid Body) as [Signal State].
    subst signal mid; change (exec p fuel (growZeroLoop sa) (growZeroStep sa s)=Ok (r,t)) in Run.
    destruct (IH _ _ _ Run) as [Signal State]; split; [exact Signal|].
    rewrite (decrement_count (locals s 8) Guard); cbn [zeroIterations].
    exact State.
Qed.
Print Assumptions grow_zero_loop.
End AguaLArenaGrowZeroLoop.
