(** Actual value validation and payload update, using a discharged reader
    invocation interface. A nonadvancing endpoint returns five zero words. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontReadNatCode AguaLFrontSubRecordCode
 AguaLFrontSubRecordClose AguaLFrontSubRecordSave AguaLFrontSubRecordContracts.
Import ListNotations X64Words AguaL AguaLFrontReadNatCode AguaLFrontSubRecordCode
 AguaLFrontSubRecordClose AguaLFrontSubRecordSave AguaLFrontSubRecordContracts.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSubRecordValue.
Definition subValueModel fuel(value:word->word->word->word)s:=
 let endpoint:=value(locals s 11%nat)(locals s 12%nat)(locals s 13%nat)in
 let ready:=setLoc s 14 endpoint in
 if U endpoint<=?U(locals s 11%nat)then Some(Returned subRecordError,ready)else
 option_map(fun t=>(Normal,t))(subSaveModel fuel ready).
Local Opaque word byte U W B UB add eqb.
Theorem sub_record_value p fuel valueName readName m value s q t:
 SubValueContract p valueName m value ->lookup p readName=Some exactReadNat ->heap s=m ->
 step p(exec p fuel)(subRecordValue valueName readName)s=Ok(q,t) ->
 subValueModel fuel value s=Some(q,t) /\ heap t=m.
Proof.
 intros Value Read Heap Run;unfold subRecordValue in Run;cbn[step evalArgs evalE bind]in Run.
 destruct(invoke p(exec p fuel)valueName[locals s 11%nat;locals s 12%nat;locals s 13%nat]s)
 as[[values after]|error]eqn:Call;cbn[bind]in Run;[|discriminate].
 destruct(Value fuel s(locals s 11%nat)(locals s 12%nat)(locals s 13%nat)values after Heap Call)as[Values Same].
 subst values after;cbn[setLocs hd tl step evalC evalE evalCmp bind setLoc locals Nat.eqb]in Run.
 unfold subValueModel.
 destruct(U(value(locals s 11%nat)(locals s 12%nat)(locals s 13%nat))<=?U(locals s 11%nat));cbn[bind]in Run.
 - rewrite sub_record_fail in Run;cbn[bind]in Run;inversion Run;subst;split;reflexivity.
 - pose proof(sub_record_save p fuel readName _ q t Read Run)as[Normal Model];subst q;
   rewrite Model;split;[reflexivity|rewrite(sub_save_heap _ _ _ Model);exact Heap].
Qed.
End AguaLFrontSubRecordValue.
Print Assumptions AguaLFrontSubRecordValue.sub_record_value.
