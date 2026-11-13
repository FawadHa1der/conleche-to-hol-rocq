(** Successful execution of the actual rehash While implements the complete
    finite rehash model, including the final moved-count and physical memory. *)
From Stdlib Require Import ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoRehashCode
  AguaLArenaMemoRehashModel AguaLArenaMemoRehashState AguaLArenaMemoRehashStep.
Import X64Words AguaL AguaLArenaMemoRehashCode
  AguaLArenaMemoRehashModel AguaLArenaMemoRehashState AguaLArenaMemoRehashStep.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoRehashLoop.
Local Opaque U W add memoRehashStep.
Theorem memo_rehash_loop p fuel array s r final :
  exec p fuel (memoRehashLoop array) s=Ok(r,final) ->
  r=Normal /\ (forall x,(x<9)%nat -> x<>3%nat -> x<>4%nat -> x<>5%nat -> locals final x=locals s x) /\
  memoRehashAt array s=Some(heap final,locals final 5).
Proof.
  revert s r final;induction fuel as [|fuel IH];intros s r final Run;[discriminate|].
  change (step p (exec p fuel) (memoRehashLoop array) s=Ok(r,final)) in Run.
  unfold memoRehashLoop in Run;cbn [step evalC evalE evalCmp bind] in Run.
  destruct (U (locals s 3)<?U (locals s 7)) eqn:Less;cbn [bind] in Run.
  - destruct (step p (exec p fuel) (memoRehashStep array) s) as [[signal mid]|error] eqn:Body;cbn [bind] in Run;[|discriminate].
    destruct (memo_rehash_step p fuel array s signal mid (proj1 (Z.ltb_lt _ _) Less) Body)
      as [Signal [Fields [Cursor Model]]];subst signal.
    change (exec p fuel (memoRehashLoop array) mid=Ok(r,final)) in Run.
    destruct (IH mid r final Run) as [Signal [FinalFields Result]];split;[exact Signal|split].
    + intros x Range X Y Z;rewrite FinalFields by assumption;apply Fields;assumption.
    + rewrite Model;exact Result.
  - injection Run as Signal State;subst r final;split;[reflexivity|split].
    + intros;reflexivity.
    + unfold memoRehashAt;apply memo_rehash_done;apply Z.ltb_ge;exact Less.
Qed.
Print Assumptions memo_rehash_loop.
End AguaLArenaMemoRehashLoop.
