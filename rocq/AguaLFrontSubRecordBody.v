(** One complete real object-loop iteration: next_member, closing checks,
    field membership, duplicate checks, value validation and payload update. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontReadNatCode AguaLFrontMemberTotal AguaLFrontSubBitCode
 AguaLFrontSubRecordCode AguaLFrontSubRecordClose AguaLFrontSubRecordContracts AguaLFrontSubRecordField.
Import ListNotations X64Words AguaL AguaLFrontReadNatCode AguaLFrontMemberTotal AguaLFrontSubBitCode
 AguaLFrontSubRecordCode AguaLFrontSubRecordClose AguaLFrontSubRecordContracts AguaLFrontSubRecordField.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSubRecordBody.
Definition subAfterMember bitName valueName readName:=
 Seq(Ite(Compare Eq(Var 10)(Const(W 0)))subRecordFail Skip)
 (Seq(Ite(Compare Eq(Var 10)(Const(W 1)))subRecordClose Skip)(subRecordField bitName valueName readName)).
Definition subAfterModel fuel value s:=
 if eqb(locals s 10%nat)(W 0)then Some(Returned subRecordError,s)else
 if eqb(locals s 10%nat)(W 1)then Some(Returned(subCloseValue s),s)else subFieldModel fuel value s.
Definition subBodyModel fuel value s:=
 subAfterModel fuel value(setLocs s[10%nat;11%nat;4%nat;12%nat;13%nat]
 (nextMemberValue(heap s)(locals s 3%nat)(locals s 4%nat))).
Local Opaque word byte U W B UB add eqb subCloseValue subFieldModel.
Theorem sub_after_member p fuel bitName valueName readName m value s q t:
 lookup p bitName=Some exactSubBit ->SubValueContract p valueName m value ->lookup p readName=Some exactReadNat ->
 heap s=m ->step p(exec p fuel)(subAfterMember bitName valueName readName)s=Ok(q,t) ->
 subAfterModel fuel value s=Some(q,t) /\ heap t=m.
Proof.
 intros Bit Value Read Heap Run;unfold subAfterMember in Run;unfold subAfterModel;
 cbn[step evalC evalE evalCmp bind]in Run;destruct(eqb(locals s 10%nat)(W 0));cbn[bind]in Run.
 - rewrite sub_record_fail in Run;cbn[bind]in Run;inversion Run;subst;split;reflexivity.
 - cbn[step evalC evalE evalCmp bind]in Run;destruct(eqb(locals s 10%nat)(W 1));cbn[bind]in Run.
   + destruct(step p(exec p fuel)subRecordClose s)as[[r after]|error]eqn:Close;cbn[bind]in Run;[|discriminate].
     destruct(sub_record_close p(exec p fuel)s r after Close)as[Return Same];subst r after;
     inversion Run;subst;split;reflexivity.
   + eapply sub_record_field;eassumption.
Qed.
Theorem sub_record_body p fuel memberName bitName valueName readName m value s q t:
 SubMemberContract p memberName m ->lookup p bitName=Some exactSubBit ->
 SubValueContract p valueName m value ->lookup p readName=Some exactReadNat ->heap s=m ->
 step p(exec p fuel)(subRecordBody memberName bitName valueName readName)s=Ok(q,t) ->
 subBodyModel fuel value s=Some(q,t) /\ heap t=m.
Proof.
 intros Member Bit Value Read Heap Run.
 change(step p(exec p fuel)(Seq(Call[10%nat;11%nat;4%nat;12%nat;13%nat]memberName[Var 3;Var 4])
 (subAfterMember bitName valueName readName))s=Ok(q,t))in Run.
 cbn[step evalArgs evalE bind]in Run.
 destruct(invoke p(exec p fuel)memberName[locals s 3%nat;locals s 4%nat]s)as[[values after]|error]eqn:Call;
 cbn[bind]in Run;[|discriminate].
 destruct(Member fuel s(locals s 3%nat)(locals s 4%nat)values after Heap Call)as[Values Same];subst values after.
 unfold subBodyModel;rewrite Heap;apply(sub_after_member p fuel bitName valueName readName m value _ q t Bit Value Read);[|exact Run].
 cbn[setLocs setLoc heap];exact Heap.
Qed.
End AguaLFrontSubRecordBody.
Print Assumptions AguaLFrontSubRecordBody.sub_record_body.
