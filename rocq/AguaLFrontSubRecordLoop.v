(** Complete actual sub_rec while loop. Model fuel follows the actual
    recursive evaluator; the loop can finish only by returning a record. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontMemberTotal AguaLFrontReadNatCode AguaLFrontSubBitCode
 AguaLFrontSubRecordCode AguaLFrontSubRecordContracts AguaLFrontSubRecordSave AguaLFrontSubRecordValue
 AguaLFrontSubRecordField AguaLFrontSubRecordBody.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontMemberTotal AguaLFrontReadNatCode AguaLFrontSubBitCode
 AguaLFrontSubRecordCode AguaLFrontSubRecordContracts AguaLFrontSubRecordSave AguaLFrontSubRecordValue
 AguaLFrontSubRecordField AguaLFrontSubRecordBody.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSubRecordLoop.
Fixpoint subRecordFuel fuel value s:option(list word*state):=match fuel with
 |O=>None|Datatypes.S fuel=>match subBodyModel fuel value s with
 |Some(Normal,next)=>subRecordFuel fuel value next
 |Some(Returned values,last)=>Some(values,last)|_=>None end end.
Local Opaque word byte U W B UB add eqb evalBin.
Lemma sub_value_not_broke fuel value s q t:subValueModel fuel value s=Some(q,t) ->q<>Broke.
Proof.
 unfold subValueModel;destruct(U(value(locals s 11%nat)(locals s 12%nat)(locals s 13%nat))<=?U(locals s 11%nat)).
 - intro Model;inversion Model;discriminate.
 - destruct(subSaveModel fuel(setLoc s 14(value(locals s 11%nat)(locals s 12%nat)(locals s 13%nat))));
   cbn[option_map];intro Model;inversion Model;discriminate.
Qed.
Lemma sub_field_not_broke fuel value s q t:subFieldModel fuel value s=Some(q,t) ->q<>Broke.
Proof.
 unfold subFieldModel;destruct(eqb(subBitValue(heap s)(locals s 1%nat)(locals s 12%nat))(W 0));
 [intro Model;inversion Model;discriminate|].
 destruct(negb(eqb(evalBin BAnd(locals s 5%nat)(subBitValue(heap s)(locals s 1%nat)(locals s 12%nat)))(W 0)));
 [intro Model;inversion Model;discriminate|apply sub_value_not_broke].
Qed.
Lemma sub_body_not_broke fuel value s q t:subBodyModel fuel value s=Some(q,t) ->q<>Broke.
Proof.
 unfold subBodyModel;generalize(setLocs s[10%nat;11%nat;4%nat;12%nat;13%nat]
 (AguaLFrontMemberTotal.nextMemberValue(heap s)(locals s 3%nat)(locals s 4%nat)));intro ready.
 unfold subAfterModel;destruct(eqb(locals ready 10%nat)(W 0));[intro Model;inversion Model;discriminate|].
 destruct(eqb(locals ready 10%nat)(W 1));[intro Model;inversion Model;discriminate|apply sub_field_not_broke].
Qed.
Theorem sub_record_loop p fuel memberName bitName valueName readName m value s q t:
 SubMemberContract p memberName m ->lookup p bitName=Some exactSubBit ->
 SubValueContract p valueName m value ->lookup p readName=Some exactReadNat ->heap s=m ->
 exec p fuel(subRecordLoop memberName bitName valueName readName)s=Ok(q,t) ->
 exists values,q=Returned values /\ subRecordFuel fuel value s=Some(values,t) /\ heap t=m.
Proof.
 intros Member Bit Value Read;revert s q t;induction fuel as[|fuel IH];intros s q t Heap Run;[discriminate|].
 change(step p(exec p fuel)(subRecordLoop memberName bitName valueName readName)s=Ok(q,t))in Run.
 unfold subRecordLoop in Run;cbn[step evalC evalE evalCmp bind]in Run;rewrite eqb_refl in Run;cbn[bind]in Run.
 destruct(step p(exec p fuel)(subRecordBody memberName bitName valueName readName)s)as[[r next]|error]eqn:Body;
 cbn[bind]in Run;[|discriminate].
 destruct(sub_record_body p fuel memberName bitName valueName readName m value s r next Member Bit Value Read Heap Body)
 as[Model Memory];pose proof(sub_body_not_broke fuel value s r next Model)as Kind.
 cbn[subRecordFuel];rewrite Model;destruct r.
 - change(exec p fuel(subRecordLoop memberName bitName valueName readName)next=Ok(q,t))in Run.
   exact(IH next q t Memory Run).
 - contradiction.
 - inversion Run;subst;exists l;repeat split;auto.
Qed.
End AguaLFrontSubRecordLoop.
Print Assumptions AguaLFrontSubRecordLoop.sub_record_loop.
