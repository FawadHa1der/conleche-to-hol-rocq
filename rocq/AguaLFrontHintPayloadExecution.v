(** Original hint payload calls derive all helper results from actual
    execution, including the checked byte loads and numeric sentinel. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontDeclMemberNatural AguaLFrontHintPayloadCode
 AguaLFrontUtf8CharModel AguaLFrontSkipCode AguaLFrontSkipExecution AguaLFrontKeyEndCode AguaLFrontKeyEndExecution
 AguaLFrontValueAtCode AguaLFrontValueAtExecution AguaLFrontNumEndCode AguaLFrontNumEndExecution
 AguaLFrontReadNatCode AguaLFrontReadNatExecution AguaLFrontReadNatValue.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontDeclMemberNatural AguaLFrontHintPayloadCode
 AguaLFrontUtf8CharModel AguaLFrontSkipCode AguaLFrontSkipExecution AguaLFrontKeyEndCode AguaLFrontKeyEndExecution
 AguaLFrontValueAtCode AguaLFrontValueAtExecution AguaLFrontNumEndCode AguaLFrontNumEndExecution
 AguaLFrontReadNatCode AguaLFrontReadNatExecution AguaLFrontReadNatValue.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontHintPayloadExecution.
Local Opaque word byte U W eqb len8 skipValue keyEndValue valueAtValue numEndValue readNatValue invoke exec.
Ltac hint_simpl Run:=cbn[bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth setLocs setLoc Nat.eqb hd tl retVal]in Run.
Theorem hint_payload_invoke p fuel name s index values final:
 lookup p name=Some exactHintPayload->lookup p "skip_ws"=Some(exactSkip whitespaceClasses)->
 lookup p "key_end"=Some exactKeyEnd->lookup p "value_at"=Some(exactValueAt "skip_ws")->
 lookup p "num_end"=Some(exactNumEnd "skip_digits")->lookup p "skip_digits"=Some(exactSkip decimalClasses)->
 lookup p "read_nat"=Some exactReadNat->
 invoke p(exec p(Datatypes.S fuel))name[index]s=Ok(values,final)->
 values=hintPayloadValue(heap s)index/\final=s.
Proof.
 intros Lookup Skip Key Value Number Digits Read Run;unfold invoke at 1 in Run;rewrite Lookup in Run.
 cbn[exactHintPayload body exec hintPayloadBody step evalC evalCmp evalE evalArgs bind locals localsInit nth]in Run.
 hint_simpl Run.
 unfold hintPayloadValue;destruct(U(len8(heap s)243)<=?U index);hint_simpl Run.
 - destruct s;injection Run as Values Final;subst;split;reflexivity.
 - unfold ld8 in Run;cbn[heap]in Run.
   destruct(getZ(bytes(heap s)243)(U index))as[b|]eqn:Byte;cbn[bind checked mapResult]in Run;[|discriminate].
   unfold utf8InputByte at 1;unfold getD;rewrite Byte;cbn[option_map].
   hint_simpl Run;destruct(eqb(W(UB b))(W 34));hint_simpl Run.
   + destruct(U(add index(W 1))<?U(len8(heap s)243))eqn:Inside;cbn[andb];hint_simpl Run.
     * unfold ld8 in Run;cbn[heap]in Run.
       destruct(getZ(bytes(heap s)243)(U(add index(W 1))))as[c|]eqn:Next;cbn[bind checked mapResult]in Run;[|discriminate].
       unfold utf8InputByte,getD;rewrite Next;cbn[option_map].
       hint_simpl Run;destruct(eqb(W(UB c))(W 97));hint_simpl Run;
       destruct s;injection Run as Values Final;subst;split;reflexivity.
     * destruct s;injection Run as Values Final;subst;split;reflexivity.
   + match type of Run with
     |context[invoke ?program(exec ?program ?remaining)"skip_ws" [?start] ?ready]=>
       destruct(invoke program(exec program remaining)"skip_ws"[start]ready)as[[vs after]|error]eqn:Call;
       cbn[bind]in Run;[|discriminate];
       destruct(skip_invoke program remaining whitespaceClasses "skip_ws"ready start vs after Skip Call)as[Values Final];subst vs after;clear Call
     end.
     repeat progress(hint_simpl Run).
     destruct(U(len8(heap s)243)<=?U(add(skipValue(heap s)whitespaceClasses(add index(W 1)))(W 1)))eqn:Inside;
      repeat progress(hint_simpl Run).
     * destruct s;injection Run as Values Final;subst;split;reflexivity.
     * match type of Run with
       |context[invoke ?program(exec ?program ?remaining)"key_end" [?start] ?ready]=>
         destruct(invoke program(exec program remaining)"key_end"[start]ready)as[[vs after]|error]eqn:Call;
         cbn[bind]in Run;[|discriminate];
         destruct(key_end_invoke program remaining "key_end"ready start vs after Key Call)as[Values Final];subst vs after;clear Call
       end.
       repeat progress(hint_simpl Run).
       destruct(U(len8(heap s)243)<=?U(keyEndValue(heap s)(add(skipValue(heap s)whitespaceClasses(add index(W 1)))(W 1))))eqn:Ending;
        repeat progress(hint_simpl Run).
       -- destruct s;injection Run as Values Final;subst;split;reflexivity.
       -- match type of Run with
          |context[invoke ?program(exec ?program ?remaining)"value_at" [?start;?last] ?ready]=>
            destruct(invoke program(exec program remaining)"value_at"[start;last]ready)as[[vs after]|error]eqn:Call;
            cbn[bind]in Run;[|discriminate];
            destruct(value_at_invoke program remaining "value_at" "skip_ws"ready start last vs after Value Skip Call)
            as[Values Final];subst vs after;clear Call
          end.
          repeat progress(hint_simpl Run).
          match type of Run with
          |context[invoke ?program(exec ?program ?remaining)"num_end" [?start] ?ready]=>
            destruct(invoke program(exec program remaining)"num_end"[start]ready)as[[vs after]|error]eqn:Call;
            cbn[bind]in Run;[|discriminate];
            destruct(num_end_invoke program remaining "num_end" "skip_digits"ready start vs after Number Digits Call)
            as[Values Final];subst vs after;clear Call
          end.
          repeat progress(hint_simpl Run).
          match type of Run with
          |context[invoke ?program(exec ?program ?remaining)"read_nat" [?start;?last] ?ready]=>
            destruct(invoke program(exec program remaining)"read_nat"[start;last]ready)as[[vs after]|error]eqn:Call;
            cbn[bind]in Run;[|discriminate];
            destruct(read_nat_invoke program remaining "read_nat"ready start last vs after Read Call)
            as[numeric[Model[Values Final]]];subst vs after;apply read_nat_model_value in Model;subst numeric
          end.
          repeat progress(hint_simpl Run).
          destruct s;injection Run as Values Final;subst;split;reflexivity.
Qed.
End AguaLFrontHintPayloadExecution.
Print Assumptions AguaLFrontHintPayloadExecution.hint_payload_invoke.
