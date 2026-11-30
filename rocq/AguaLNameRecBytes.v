(** Successful checked evaluation of the actual three byte tests equals
    the physical pool comparison, retaining the original short circuit. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaPool
 AguaLFrontIdGet AguaLNameRecPrefixCode AguaLNameRecPool.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaPool
 AguaLFrontIdGet AguaLNameRecPrefixCode AguaLNameRecPool.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLNameRecBytes.
Local Opaque U W evalBin eqb ld64.
Theorem name_rec_bytes s value:evalC nameRecBytes s=Ok value->value=recPoolBytes(heap s)(locals s 4).
Proof.
 intro Run;unfold nameRecBytes,nameRecPool in Run;cbn[evalC evalCmp evalE bind]in Run.
 change(evalBin BAdd(locals s 4)(W 1))with(add(locals s 4)(W 1))in Run.
 change(evalBin BAdd(locals s 4)(W 2))with(add(locals s 4)(W 2))in Run.
 repeat match type of Run with
 |context[if ?test then _ else _]=>let Test:=fresh "Test"in destruct test eqn:Test;cbn[bind]in Run;try discriminate
 |context[ld64 ?memory ?array ?index]=>let Read:=fresh "Read"in destruct(ld64 memory array index)eqn:Read;cbn[bind]in Run;try discriminate
 end.
 all:injection Run as Value;subst value;unfold recPoolBytes,poolRead,poolTier,poolIndex.
 all:repeat match goal with H:ld64 ?m ?a ?i=Ok ?v|-_=>
  let E:=fresh "Value"in pose proof(front_id_ld64 m a i v H)as E;clear H;rewrite E end.
 all:repeat match goal with H:eqb _ _ = _|-_=>rewrite H;clear H end;reflexivity.
Qed.
End AguaLNameRecBytes.
Print Assumptions AguaLNameRecBytes.name_rec_bytes.
