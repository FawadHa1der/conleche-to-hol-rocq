(** Construct actual slot_nat and read_nat calls at one uniform line-rec
    budget. Numeric payloads retain the emitted long-number sentinel. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontSlotNatCode
 AguaLFrontSlotNatComplete AguaLFrontReadNatCode AguaLFrontReadNatValue AguaLFrontReadNatInvocation.
Import ListNotations X64Words AguaL AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontSlotNatCode
 AguaLFrontSlotNatComplete AguaLFrontReadNatCode AguaLFrontReadNatValue AguaLFrontReadNatInvocation.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLineRecNumericCalls.
Record LineNumericCalls p call m:Prop:={
 line_slot_call:forall s position start,heap s=m->invoke p call "slot_nat"[position;start]s=Ok([slotNatValue m position start],s);
 line_read_call:forall s start ending,heap s=m->U ending<=Z.of_nat(List.length(bytes m 243))->
 invoke p call "read_nat"[start;ending]s=Ok([readNatValue m start ending],s)}.
Definition lineNumericBudget m:=(3+List.length(bytes m 243))%nat.
Local Opaque word byte U W readNatValue.
Theorem line_numeric_calls p m fuel:
 lookup p "slot_nat"=Some(exactSlotNat "num_end")->lookup p "num_end"=Some(exactNumEnd "skip_digits")->
 lookup p "skip_digits"=Some(exactSkip decimalClasses)->lookup p "read_nat"=Some exactReadNat->
 (lineNumericBudget m<=fuel)%nat->LineNumericCalls p(exec p fuel)m.
Proof.
 intros Slot Number Digits Read Enough;constructor.
 - intros s position start Heap;rewrite <-Heap;destruct fuel as[|[|[|fuel]]];try(unfold lineNumericBudget in Enough;lia).
   exact(slot_nat_complete p fuel "slot_nat" "num_end" "skip_digits" s position start Slot Number Digits).
 - intros s start ending Heap Bound;rewrite <-Heap;apply read_nat_invocation_complete;try assumption;[congruence|].
   assert(Span:(Z.to_nat(U ending-U start)<=List.length(bytes m 243))%nat).
   { destruct(Z_le_gt_dec 0(U ending-U start))as[Positive|Negative].
     - apply Nat2Z.inj_le;rewrite Z2Nat.id by lia;pose proof(U_range start);lia.
     - destruct(U ending-U start);cbn;lia. }
   unfold lineNumericBudget in Enough;lia.
Qed.
End AguaLFrontLineRecNumericCalls.
Print Assumptions AguaLFrontLineRecNumericCalls.line_numeric_calls.
