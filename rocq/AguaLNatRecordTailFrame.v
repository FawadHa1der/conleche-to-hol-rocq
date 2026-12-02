(** The original two successful recursive membership calls preserve the
    heap even before their source-name interpretation is supplied. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLSliceHasTrace AguaLNatRecordTail.
Import ListNotations X64Words AguaL AguaLSliceHasTrace AguaLNatRecordTail.
Unset Implicit Arguments.
Module AguaLNatRecordTailFrame.
Local Opaque U W add eqb invoke exec.
Theorem execution p fuel scanName s signal final:
 lookup p scanName=Some(exactSlice scanName)->
 step p(exec p fuel)(tail scanName)s=Ok(signal,final)->heap final=heap s.
Proof.
 intros Lookup Run;cbn[tail step evalArgs evalE bind]in Run.
 destruct(invoke p(exec p fuel)scanName[locals s 1;locals s 2;locals s 0;W 0]s)
  as[[returned middle]|failure]eqn:First;cbn[bind]in Run;[|discriminate].
 destruct(AguaLSliceHasTrace.execution p fuel scanName(locals s 1)(locals s 2)(locals s 0)(W 0)
  s returned middle Lookup First)as[Middle[first[Returned FirstTrace]]];subst middle returned.
 cbn[setLocs setLoc evalArgs evalE heap locals hd tl Nat.eqb bind step]in Run.
 match type of Run with
 |context[invoke p(exec p fuel)scanName ?args ?start]=>
  destruct(invoke p(exec p fuel)scanName args start)as[[returned middle]|failure]eqn:Second;
  cbn[bind]in Run;[|discriminate];
  destruct(AguaLSliceHasTrace.execution p fuel scanName(locals s 3)(locals s 4)(locals s 0)(W 0)
   start returned middle Lookup Second)as[Middle[second[Returned SecondTrace]]];subst middle returned
 end.
 cbn[setLocs setLoc evalArgs evalE evalC evalCmp heap locals hd tl Nat.eqb bind step]in Run.
 destruct(eqb first(W 0)),(eqb second(W 0));cbn[negb bind step evalArgs evalE]in Run;
  injection Run as Signal Final;subst final;reflexivity.
Qed.
End AguaLNatRecordTailFrame.
Print Assumptions AguaLNatRecordTailFrame.execution.
