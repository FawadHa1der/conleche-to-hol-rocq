(** Both actual child calls in a decimal allocator iteration refine their
    checked models. No supplied call witness or arithmetic oracle is needed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaPool
 AguaLFrontNatLiteralArithmeticCode AguaLFrontDecChunkModel AguaLFrontDecChunkInvoke AguaLFrontNatMadModel AguaLFrontNatMadInvoke
 AguaLFrontNatDecCode AguaLFrontNatDecModel AguaLFrontNatDecWrites.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaPool
 AguaLFrontNatLiteralArithmeticCode AguaLFrontDecChunkModel AguaLFrontDecChunkInvoke AguaLFrontNatMadModel AguaLFrontNatMadInvoke
 AguaLFrontNatDecCode AguaLFrontNatDecModel AguaLFrontNatDecWrites.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatDecCalculate.
Definition NatDecKeep s final:=forall j,In j[0%nat;1%nat;2%nat;9%nat;10%nat]->locals final j=locals s j.
Local Opaque U W add natDecAppend.
Theorem nat_dec_calculate p fuel chunkName madName s signal final:
 lookup p chunkName=Some exactDecChunk->lookup p madName=Some exactNatMad->
 step p(exec p fuel)(natDecCalculate chunkName madName)s=Ok(signal,final)->
 signal=Normal /\NatDecKeep s final /\
 natDecCalculateModel fuel(heap s)(locals s 2)(locals s 3)(locals s 4)(locals s 5)(locals s 9)(locals s 10)=Some(locals final 3,locals final 4,heap final).
Proof.
 intros Chunk Mad Run;cbn[natDecCalculate step evalArgs evalE bind]in Run.
 destruct(invoke p(exec p fuel)chunkName[locals s 4;locals s 5]s)as[[values after]|error]eqn:ChunkCall;cbn[bind]in Run;[|discriminate].
 destruct(dec_chunk_invoke p chunkName fuel s(locals s 4)(locals s 5)values after Chunk ChunkCall)as[Same[value[power[Values Model]]]].
 subst after values;cbn[setLocs hd tl step evalArgs evalE bind setLoc locals Nat.eqb]in Run.
 set(ready:=setLoc(setLoc s 6 value)7 power)in *.
 destruct(invoke p(exec p fuel)madName[locals s 2;locals s 3;power;value]ready)as[[values after]|error]eqn:MadCall;cbn[bind]in Run;[|discriminate].
 destruct(nat_mad_invoke p madName fuel ready(locals s 2)(locals s 3)power value values after Mad MadCall)as[Locals[carry[Values Update]]].
 subst values;destruct after as[m loc];cbn[locals]in Locals;subst loc;cbn[heap]in Update.
 cbn[setLocs hd tl]in Run;set(stored:=setLoc(State m(locals ready))8 carry)in *.
 destruct(step p(exec p fuel)natDecAppend stored)as[[r middle]|error]eqn:Append;cbn[bind]in Run;[|discriminate].
 destruct(nat_dec_append p(exec p fuel)stored r middle Append)as[Normal[AppModel Keep]].
 subst r;cbn[step evalE evalBin bind]in Run;injection Run as Signal Final;subst signal final.
 split;[reflexivity|split].
 - intros j InJ;cbn in InJ;repeat destruct InJ as[<-|InJ];try contradiction;
   cbn[setLoc locals Nat.eqb];rewrite Keep by discriminate;reflexivity.
 - unfold natDecCalculateModel;rewrite Model;change(heap ready)with(heap s)in Update;rewrite Update.
   change(natDecAppendModel m(locals s 9)(locals s 10)(locals s 3)carry=Some(locals middle 3,heap middle))in AppModel.
   rewrite AppModel;f_equal;cbn[setLoc heap locals Nat.eqb];rewrite(Keep 4%nat ltac:(discriminate)),(Keep 5%nat ltac:(discriminate));reflexivity.
Qed.
End AguaLFrontNatDecCalculate.
Print Assumptions AguaLFrontNatDecCalculate.nat_dec_calculate.
