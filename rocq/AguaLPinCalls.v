(** Literal chains of calls to the original initialized reserved-pin
    accessor, as used by nat_op_names and nat_div_mod_names. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLPinAt.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLPinAt.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPinCalls.
Fixpoint calls name(reads:list(nat*nat))tail:=match reads with
 |[]=>tail
 |(destination,index)::rest=>Seq(Call[destination]name[Const(W(Z.of_nat index))])(calls name rest tail)
 end.
Definition loaded s destination index:=
 setLoc s destination(readWord(heap s)(tier0 128)(add(W 1)(W(Z.of_nat index)))).
Fixpoint loadedAll s(reads:list(nat*nat)):=match reads with
 |[]=>s
 |(destination,index)::rest=>loadedAll(loaded s destination index)rest
 end.
Local Opaque U W add readWord exec invoke.
Theorem execution p fuel name reads tail s signal final:
 lookup p name=Some exactPinAt->
 step p(exec p fuel)(calls name reads tail)s=Ok(signal,final)->
 step p(exec p fuel)tail(loadedAll s reads)=Ok(signal,final).
Proof.
 intro Lookup;revert s;induction reads as[|[destination index]rest IH];intros s Run;[exact Run|].
 cbn[calls step evalArgs evalE bind]in Run.
 destruct(invoke p(exec p fuel)name[W(Z.of_nat index)]s)as[[returned middle]|failure]eqn:Call;
  cbn[bind]in Run;[|discriminate].
 destruct(AguaLPinAt.execution p fuel name(W(Z.of_nat index))s returned middle Lookup Call)
  as[Values[Middle[Bound Initialized]]];subst returned middle.
 apply IH;exact Run.
Qed.
Theorem heap_preserved s reads:heap(loadedAll s reads)=heap s.
Proof.
 revert s;induction reads as[|[destination index]rest IH];intro s;[reflexivity|].
 cbn[loadedAll];rewrite IH;reflexivity.
Qed.
End AguaLPinCalls.
Print Assumptions AguaLPinCalls.execution.
