(** The outer ground-dependency branch either leaves memory unchanged or
    invokes the original closure on the decoded source position. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLHoistGroundDecision.
Import ListNotations X64Words AguaL AguaLHoistGroundDecision.
Unset Implicit Arguments.
Module AguaLHoistGroundAction.
Inductive Action p closureName index order target stack found:mem->mem->Prop:=
 |skip m:groundGuard index found=false->Action p closureName index order target stack found m m
 |take fuel start values after:
  groundGuard index found=true->
  invoke p(exec p fuel)closureName[index;sub found(W 1);order;target;stack]start=Ok(values,after)->
  Action p closureName index order target stack found(heap start)(heap after).
Theorem cases p closureName index order target stack found before after:
 Action p closureName index order target stack found before after->
 (groundGuard index found=false/\after=before)\/
 (groundGuard index found=true/\exists fuel start values final,
   heap start=before/\heap final=after/\
   invoke p(exec p fuel)closureName[index;sub found(W 1);order;target;stack]start=Ok(values,final)).
Proof.
 intro Run;destruct Run.
 - left;split;[assumption|reflexivity].
 - right;split;[assumption|];exists fuel,start,values,after;repeat split;try reflexivity;assumption.
Qed.
End AguaLHoistGroundAction.
Print Assumptions AguaLHoistGroundAction.cases.
