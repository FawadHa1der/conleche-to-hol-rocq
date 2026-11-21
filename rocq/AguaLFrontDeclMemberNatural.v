(** Actual declaration name/type/value fields retain the exact numeric
    payload produced by slot_nat followed by read_nat. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontDeclMemberPayloadCode AguaLFrontSlotNatCode
 AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontSlotNatExecution AguaLFrontReadNatCode
 AguaLFrontReadNatExecution AguaLFrontReadNatValue.
Import ListNotations X64Words AguaL AguaLFrontDeclMemberPayloadCode AguaLFrontSlotNatCode
 AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontSlotNatExecution AguaLFrontReadNatCode
 AguaLFrontReadNatExecution AguaLFrontReadNatValue.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclMemberNatural.
Definition declNaturalResult(key ending number n ps ty value hint height flags:word):=
 if eqb key(W 34)then[ending;number;ps;ty;value;hint;height;flags]else
 if eqb key(W 61)then[ending;n;ps;number;value;hint;height;flags]else
 [ending;n;ps;ty;number;hint;height;flags].
Local Opaque word byte U W eqb invoke exec slotNatValue readNatValue.
Ltac normalize_constants Run:=repeat match type of Run with
 |context[eqb(W ?a)(W ?b)]=>let value:=eval vm_compute in(eqb(W a)(W b))in change(eqb(W a)(W b))with value in Run
 end;cbn[bind step evalC evalCmp evalE evalArgs heap locals localsInit nth setLocs setLoc Nat.eqb hd tl retVal]in Run.
Theorem decl_member_natural p fuel name s position key start n ps ty value hint height flags returned final:
 lookup p name=Some exactDeclMemberPayload->
 lookup p "slot_nat"=Some(exactSlotNat "num_end")->lookup p "num_end"=Some(exactNumEnd "skip_digits")->
 lookup p "skip_digits"=Some(exactSkip decimalClasses)->lookup p "read_nat"=Some exactReadNat->
 (key=W 34\/key=W 61\/key=W 65)->
 invoke p(exec p(Datatypes.S fuel))name[position;key;start;n;ps;ty;value;hint;height;flags]s=Ok(returned,final)->
 final=s /\returned=declNaturalResult key(slotNatValue(heap s)position start)
 (readNatValue(heap s)start(slotNatValue(heap s)position start))n ps ty value hint height flags.
Proof.
 intros Lookup Slot Number Digits Read Keys Run;destruct Keys as[->|[->| ->]].
 all:unfold invoke at 1 in Run;rewrite Lookup in Run;
 cbn[exactDeclMemberPayload body exec declMemberPayloadBody step evalC evalCmp evalE evalArgs bind locals localsInit nth]in Run;
 normalize_constants Run.
 all:match type of Run with
 |context[invoke ?program(exec ?program ?remaining)"slot_nat" ?args ?ready]=>
 destruct(invoke program(exec program remaining)"slot_nat"args ready)as[[sv ss]|error]eqn:SlotCall;cbn[bind]in Run;[|discriminate];
 destruct(slot_nat_invoke program remaining "slot_nat" "num_end" "skip_digits"ready position start sv ss Slot Number Digits SlotCall)
 as[SV SS];subst sv ss
 end.
 all:normalize_constants Run.
 all:match type of Run with
 |context[invoke ?program(exec ?program ?remaining)"read_nat" [?index;?ending] ?ready]=>
 destruct(invoke program(exec program remaining)"read_nat"[index;ending]ready)as[[rv rs]|error]eqn:ReadCall;cbn[bind]in Run;[|discriminate];
 destruct(read_nat_invoke program remaining "read_nat"ready index ending rv rs Read ReadCall)
 as[numeric[Model[RV RS]]];subst rv rs;apply read_nat_model_value in Model;subst numeric
 end.
 all:normalize_constants Run;normalize_constants Run;
 destruct s;injection Run as Returned Final;subst;split;reflexivity.
Qed.
End AguaLFrontDeclMemberNatural.
Print Assumptions AguaLFrontDeclMemberNatural.decl_member_natural.
