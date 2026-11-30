(** Accepted original vi_np_go traversals establish exact source parameter
    agreement across every remaining stored type record. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFirstCallAccepted
 AguaLFrontIdGet AguaLFrontInductiveTypeStored AguaLFrontInductiveTypeVector AguaLFrontInductiveTypeCheckCode
 AguaLFrontInductiveRecTraversalSource AguaLFrontInductiveCtorCheckArithmetic AguaLInductiveTelescope.
Import ListNotations ScanTypes X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFirstCallAccepted
 AguaLFrontIdGet AguaLFrontInductiveTypeStored AguaLFrontInductiveTypeVector AguaLFrontInductiveTypeCheckCode
 AguaLFrontInductiveRecTraversalSource AguaLFrontInductiveCtorCheckArithmetic AguaLInductiveTelescope.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInductiveParameters.
Local Opaque U W add mul eqb ld64 exec invoke.
Theorem inductive_parameters p fuel:lookup p "vi_np_go"=Some exactViNpGo->
 forall s base records params start returned final,TypeVector(heap s)base records->
 Z.of_nat(List.length records)<wordModulus->Z.of_nat start<wordModulus->Z.of_nat params<wordModulus->
 invoke p(exec p fuel)"vi_np_go"[base;W(Z.of_nat(List.length records));W(Z.of_nat params);W(Z.of_nat start)]s=Ok(returned,final)->
 final=s/\returned=[W 0]/\RecordsCheckedFrom start(fun record=>typeNumParams record=params)records.
Proof.
 intro Lookup;induction fuel as[|fuel IH];intros s base records params start returned final Records CountBound StartBound ParamsBound Run.
 - exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run).
 - apply invoke_body with(fd:=exactViNpGo)in Run;[|exact Lookup].
   destruct Run as[signal[last[Body[Returned Final]]]].
   change(step p(exec p fuel)viNpGoBody(State(heap s)(localsInit[base;W(Z.of_nat(List.length records));W(Z.of_nat params);W(Z.of_nat start)]))=Ok(signal,last))in Body.
   set(initial:=State(heap s)(localsInit[base;W(Z.of_nat(List.length records));W(Z.of_nat params);W(Z.of_nat start)]))in *.
   unfold viNpGoBody in Body;cbn[step evalC evalCmp evalE evalBin evalArgs bind initial heap locals localsInit nth]in Body.
   rewrite !U_W,!Z.mod_small in Body by lia.
   destruct(Z.leb(Z.of_nat(List.length records))(Z.of_nat start))eqn:Done;cbn[bind]in Body.
   + apply Z.leb_le in Done;injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned.
     split;[destruct s;reflexivity|split;[exact Returned|]].
     intros index record Index Record;assert((index<List.length records)%nat)by(apply nth_error_Some;rewrite Record;discriminate);lia.
   + apply Z.leb_gt in Done;destruct(nth_error records start)as[record|]eqn:Record;[|apply nth_error_None in Record;lia].
     destruct(Records start record Record)as[Owned Stored].
     pose proof(Stored 9%nat ltac:(lia))as[Cell ParamBound];cbn[TypeFieldStored typeFieldValue typeFieldOffset]in Cell,ParamBound.
     change(readWord(heap s)(tier0 70)(add(typeAddress base start)(W 10))=W(Z.of_nat(typeNumParams record)))in Cell.
     cbn[initial heap locals localsInit nth]in Body;rewrite type_address_word in Body.
     destruct(ld64(heap s)(tier0 70)(add(typeAddress base start)(W 10)))as[value|error]eqn:Read;cbn[bind]in Body;[|discriminate].
     pose proof(front_id_ld64 _ _ _ _ Read)as Value;rewrite Cell in Value;subst value.
     destruct(eqb(W(Z.of_nat(typeNumParams record)))(W(Z.of_nat params)))eqn:SameParams;cbn[negb bind]in Body;[|discriminate].
     apply eqb_spec in SameParams;apply(natural_words_equal _ _ ParamBound ParamsBound)in SameParams.
     cbn[initial heap locals localsInit nth]in Body;rewrite successor_word in Body.
     match type of Body with context[invoke ?program ?continuation "vi_np_go" ?args ?state]=>
      destruct(invoke program continuation "vi_np_go" args state)as[[values after]|error]eqn:Call
     end;cbn[bind]in Body;[|discriminate].
     destruct(IH initial base records params(Datatypes.S start)values after Records CountBound ltac:(rewrite Nat2Z.inj_succ;lia)ParamsBound Call)
      as[After[Values Tail]];subst after values;cbn[setLocs setLoc heap locals Nat.eqb hd tl]in Body.
     injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned;split;[destruct s;reflexivity|split;[exact Returned|]].
     intros index r Bound R;destruct(Nat.eq_dec index start)as[Same|Other].
     * subst index;rewrite Record in R;injection R as Same;subst r;exact SameParams.
     * exact(Tail index r ltac:(lia)R).
Qed.
End AguaLInductiveParameters.
Print Assumptions AguaLInductiveParameters.inductive_parameters.
