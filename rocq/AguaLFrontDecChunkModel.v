(** Finite exact execution model of dec_chunk. It preserves finite-word
    cursor/decimal arithmetic; checked source loads are justified by execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontNatLiteralArithmeticCode AguaLFrontReadNatScalar.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontNatLiteralArithmeticCode AguaLFrontReadNatScalar.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDecChunkModel.
Fixpoint decChunkModel fuel m start length position acc power:=match fuel with
|O=>None
|Datatypes.S fuel=>if U position<?U length then decChunkModel fuel m start length(add position(W 1))
 (decimalStep m(add start position)acc)(mul power(W 10))else Some(acc,power)
end.
Local Opaque word byte U W B UB add sub mul evalBin.
Theorem dec_chunk_iteration p k s signal final:step p k decChunkIteration s=Ok(signal,final)->
 signal=Normal /\heap final=heap s /\locals final 0=locals s 0 /\locals final 1=locals s 1 /\
 locals final 2=decimalStep(heap s)(add(locals s 0)(locals s 4))(locals s 2) /\
 locals final 3=mul(locals s 3)(W 10) /\locals final 4=add(locals s 4)(W 1).
Proof.
 intro Run;cbn[decChunkIteration step evalE evalArgs bind]in Run;unfold ld8 in Run.
 destruct(getZ(bytes(heap s)243)(U(evalBin BAdd(locals s 0)(locals s 4))))as[b|]eqn:Read;
 cbn[checked bind mapResult step evalE evalArgs heap setLoc locals Nat.eqb]in Run;[|discriminate].
 injection Run as Signal Final;subst signal final;repeat split;try reflexivity.
 unfold decimalStep,getD;change(getZ(bytes(heap s)243)(U(add(locals s 0)(locals s 4)))=Some b)in Read.
 rewrite Read;reflexivity.
Qed.
Theorem dec_chunk_loop p:forall fuel s signal final,exec p fuel decChunkLoop s=Ok(signal,final)->
 signal=Normal /\heap final=heap s /\locals final 0=locals s 0 /\locals final 1=locals s 1 /\
 decChunkModel fuel(heap s)(locals s 0)(locals s 1)(locals s 4)(locals s 2)(locals s 3)=Some(locals final 2,locals final 3).
Proof.
 induction fuel as[|fuel IH];intros s signal final Run;[discriminate|].
 change(step p(exec p fuel)decChunkLoop s=Ok(signal,final))in Run.
 cbn[decChunkLoop step evalC evalE evalCmp bind]in Run;cbn[decChunkModel].
 destruct(U(locals s 4)<?U(locals s 1))eqn:More;cbn[bind]in Run.
 - destruct(step p(exec p fuel)decChunkIteration s)as[[sig middle]|error]eqn:Iteration;cbn[bind]in Run;[|discriminate].
   destruct(dec_chunk_iteration p(exec p fuel)s sig middle Iteration)as(Normal & Memory & Start & Length & Acc & Power & Position).
   subst sig;cbn[bind]in Run;change(exec p fuel decChunkLoop middle=Ok(signal,final))in Run.
   destruct(IH _ _ _ Run)as(Normal & Memory' & Start' & Length' & Model).
   rewrite Memory,Start,Length,Position,Acc,Power in Model.
   split;[exact Normal|split;[now rewrite Memory',Memory|split;[now rewrite Start',Start|split;[now rewrite Length',Length|exact Model]]]].
 - injection Run as Signal Final;subst signal final;repeat split;reflexivity.
Qed.
End AguaLFrontDecChunkModel.
Print Assumptions AguaLFrontDecChunkModel.dec_chunk_loop.
