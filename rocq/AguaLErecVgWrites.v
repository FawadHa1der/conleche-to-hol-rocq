(** Source-only draft outside the frozen enclosing-call firstcheck packet.
    The exact value-group suffix reads each field after the previous write;
    no nonalias assumption is used to replace those reads prematurely. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import X64CompilerBin.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLArenaMemory.
From ConLeche Require Import AguaLFrontIdGet.
From ConLeche Require Import AguaLErecVgCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet AguaLErecVgCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLErecVgWrites.
Definition vgSet m base pointer offset := set64 m(tier0 136)(add base(W offset))
 (readWord m(tier0 136)(add pointer(W offset))).
Definition vgMemory m base pointer kind :=
 vgSet(vgSet(vgSet(vgSet(vgSet(set64 m(tier0 136)base kind)
  base pointer 1)base pointer 2)base pointer 3)base pointer 4)base pointer 5.
Local Opaque U W add ld64 readWord set64 bound.
Theorem one p interpreter offset s signal final :
 step p interpreter(vgCopy offset)s=Ok(signal,final)->
 signal=Normal/\final=State(vgSet(heap s)(locals s 2%nat)(locals s 0%nat)offset)(locals s).
Proof.
 intro Run;cbn[vgCopy step evalE evalBin bind]in Run.
 destruct(ld64(heap s)(tier0 136)(add(locals s 0%nat)(W offset)))as[value|error]eqn:Load;
  cbn[bind]in Run;[|discriminate].
 destruct(bound(add(locals s 2%nat)(W offset))(words(heap s)(tier0 136)))eqn:Bound;
  cbn[bind setHeap]in Run;[|discriminate].
 injection Run as Signal Final;subst signal final.
 split;[reflexivity|unfold vgSet;rewrite(front_id_ld64 _ _ _ _ Load);reflexivity].
Qed.
Local Opaque vgCopy.
Theorem execution p interpreter s signal final :
 step p interpreter vgWrites s=Ok(signal,final)->
 signal=Returned[locals s 2%nat]/\
 final=State(vgMemory(heap s)(locals s 2%nat)(locals s 0%nat)(locals s 1%nat))(locals s).
Proof.
 intro Run;cbn[vgWrites step evalE bind]in Run.
 destruct(bound(locals s 2%nat)(words(heap s)(tier0 136)))eqn:Bound;
  cbn[bind]in Run;[|discriminate].
 repeat match type of Run with
 |context[step p interpreter(vgCopy ?offset)?before]=>
  let tag:=fresh "tag" in let after:=fresh "after" in let error:=fresh "error" in
  let Call:=fresh "Copy" in let Signal:=fresh "Signal" in let State:=fresh "State" in
  destruct(step p interpreter(vgCopy offset)before)as[[tag after]|error]eqn:Call;
  cbn[bind]in Run;[|discriminate];
  destruct(one p interpreter offset before tag after Call)as[Signal State];
  subst tag after;cbn[step bind heap locals setHeap]in Run
 end.
 cbn[evalArgs evalE bind heap locals setHeap]in Run.
 injection Run as Signal Final;subst signal final;split;reflexivity.
Qed.
End AguaLErecVgWrites.
Print Assumptions AguaLErecVgWrites.execution.
