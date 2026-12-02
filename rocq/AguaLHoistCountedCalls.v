(** Ordered actual child calls with all shared context arguments fixed and
    the returned stack count threaded from one call into the next. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64Words AguaL AguaLHoistPairTrace AguaLHoistChildrenCalls.
Import ListNotations X64Words AguaL AguaLHoistPairTrace.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLHoistCountedCalls.
Inductive Calls(p:program)(fuel:nat)(index current target stack limit:word):
 list word->word->mem->word->mem->Prop:=
 |done count m:Calls p fuel index current target stack limit[]count m count m
 |next key rest count start returned middle finalCount final:
   invoke p(exec p fuel)"hoist_walk"[key;index;current;target;stack;count;limit]start=Ok(returned,middle)->
   Calls p fuel index current target stack limit rest(walkCount returned)(heap middle)finalCount final->
   Calls p fuel index current target stack limit(key::rest)count(heap start)finalCount final.
Theorem single p fuel index current target stack limit key count start returned final:
 invoke p(exec p fuel)"hoist_walk"[key;index;current;target;stack;count;limit]start=Ok(returned,final)->
 Calls p fuel index current target stack limit[key]count(heap start)(walkCount returned)(heap final).
Proof. intro Call;eapply next;[exact Call|constructor]. Qed.
Theorem erase p fuel index current target stack limit keys count first finalCount last:
 Calls p fuel index current target stack limit keys count first finalCount last->
 AguaLHoistChildrenCalls.Calls p fuel keys first last.
Proof. intro Run;induction Run;[constructor|eapply AguaLHoistChildrenCalls.next;[eassumption|exact IHRun]]. Qed.
Theorem append p fuel index current target stack limit left middle right count first middleCount finalCount last:
 Calls p fuel index current target stack limit left count first middleCount middle->
 Calls p fuel index current target stack limit right middleCount middle finalCount last->
 Calls p fuel index current target stack limit(left++right)count first finalCount last.
Proof. intros Prefix Suffix;induction Prefix;cbn[app];[exact Suffix|eapply next;[eassumption|exact(IHPrefix Suffix)]]. Qed.
End AguaLHoistCountedCalls.
Print Assumptions AguaLHoistCountedCalls.append.
