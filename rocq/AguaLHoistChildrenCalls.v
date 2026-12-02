(** Actual recursive expression calls in their physical heap order.
    Argument/count threading is independently retained by the exact arm traces;
    this projection isolates the call sequence needed for reference coverage. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words AguaL.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLHoistChildrenCalls.
Inductive Calls(p:program)(fuel:nat):list word->mem->mem->Prop:=
 |done m:Calls p fuel [] m m
 |next key rest start index current target stack count limit returned middle last:
   invoke p(exec p fuel)"hoist_walk"[key;index;current;target;stack;count;limit]start=Ok(returned,middle)->
   Calls p fuel rest(heap middle)last->
   Calls p fuel(key::rest)(heap start)last.
Theorem single p fuel key start index current target stack count limit returned final:
 invoke p(exec p fuel)"hoist_walk"[key;index;current;target;stack;count;limit]start=Ok(returned,final)->
 Calls p fuel[key](heap start)(heap final).
Proof. intro Call;eapply next;[exact Call|constructor]. Qed.
Theorem append p fuel left middle right first last:
 Calls p fuel left first middle->Calls p fuel right middle last->
 Calls p fuel(left++right)first last.
Proof. intros Prefix Suffix;induction Prefix;cbn[app];[exact Suffix|eapply next;eauto]. Qed.
End AguaLHoistChildrenCalls.
