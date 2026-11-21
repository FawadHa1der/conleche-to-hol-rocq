(** All iterations of the actual nat_dec while loop compose its two child
    computations and checked carry append; loop-local state is retained. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontNatLiteralArithmeticCode
 AguaLFrontNatDecCode AguaLFrontNatDecModel AguaLFrontNatDecCalculate.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontNatLiteralArithmeticCode
 AguaLFrontNatDecCode AguaLFrontNatDecModel AguaLFrontNatDecCalculate.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatDecLoop.
Local Opaque U W add sub natDecCalculate.
Theorem nat_dec_iteration p fuel chunkName madName s signal final:
 lookup p chunkName=Some exactDecChunk->lookup p madName=Some exactNatMad->
 step p(exec p fuel)(natDecIteration chunkName madName)s=Ok(signal,final)->
 signal=Normal /\NatDecKeep s final /\
 natDecNext fuel(heap s)(locals s 2)(locals s 3)(locals s 4)(locals s 1)(locals s 9)(locals s 10)=Some(locals final 3,locals final 4,heap final).
Proof.
 intros Chunk Mad Run;cbn[natDecIteration step evalArgs evalC evalCmp evalE evalBin bind setLoc heap locals Nat.eqb]in Run.
 unfold natDecNext,natDecChunkLength;destruct(U(W 19)<?U(sub(locals s 1)(locals s 4)))eqn:Long;
 cbn[step evalE bind]in Run.
 all:destruct(nat_dec_calculate p fuel chunkName madName _ _ _ Chunk Mad Run)as[Normal[Keep Model]];
 split;[exact Normal|split;[|exact Model]].
 all:intros j InJ;rewrite(Keep j InJ);cbn in InJ;repeat destruct InJ as[<-|InJ];try contradiction;reflexivity.
Qed.
Theorem nat_dec_loop p chunkName madName:
 lookup p chunkName=Some exactDecChunk->lookup p madName=Some exactNatMad->
 forall fuel s signal final,exec p fuel(natDecLoop chunkName madName)s=Ok(signal,final)->
 signal=Normal /\NatDecKeep s final /\
 natDecLoopModel fuel(heap s)(locals s 2)(locals s 3)(locals s 4)(locals s 1)(locals s 9)(locals s 10)=Some(locals final 3,heap final).
Proof.
 intros Chunk Mad;induction fuel as[|fuel IH];intros s signal final Run;[discriminate|].
 cbn[exec natDecLoop step evalC evalCmp evalE bind]in Run;cbn[natDecLoopModel].
 destruct(U(locals s 4)<?U(locals s 1))eqn:More;cbn[bind]in Run.
 - destruct(step p(exec p fuel)(natDecIteration chunkName madName)s)as[[sig middle]|error]eqn:Iteration;cbn[bind]in Run;[|discriminate].
   destruct(nat_dec_iteration p fuel chunkName madName s sig middle Chunk Mad Iteration)as[Normal[Keep Next]].
   subst sig;cbn[bind]in Run;rewrite Next.
   destruct(IH _ _ _ Run)as[Normal[Keep' Model]].
   rewrite(Keep 2%nat ltac:(simpl;tauto)),(Keep 1%nat ltac:(simpl;tauto)),(Keep 9%nat ltac:(simpl;tauto)),(Keep 10%nat ltac:(simpl;tauto))in Model.
   split;[exact Normal|split;[intros j InJ;rewrite(Keep' j InJ);apply Keep;exact InJ|exact Model]].
 - injection Run as Signal Final;subst signal final;split;[reflexivity|split;[unfold NatDecKeep;intros;reflexivity|reflexivity]].
Qed.
End AguaLFrontNatDecLoop.
Print Assumptions AguaLFrontNatDecLoop.nat_dec_loop.
