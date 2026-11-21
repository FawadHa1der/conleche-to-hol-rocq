(** Exact checked memory transition of the original nat_mad. Both the pool
    load and the physical destination bound are retained in this model. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaPool AguaLFrontNatMadArithmetic AguaLFrontNatLiteralArithmeticCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaPool AguaLFrontNatMadArithmetic AguaLFrontNatLiteralArithmeticCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatMadModel.
Definition natMadNext m offset multiplier carry position tier base:=
 match getZ(words m(tierA 0(poolTier(add offset position))))(U(poolIndex(add offset position)))with
 |None=>None|Some x=>if bound(add base position)(words m(tierA 0 tier))then
 Some(madCarry x multiplier carry,set64 m(tierA 0 tier)(add base position)(madLow x multiplier carry))else None end.
Fixpoint natMadModel fuel m offset length multiplier carry position tier base:=match fuel with
|O=>None
|Datatypes.S fuel=>if U position<?U length then
 match natMadNext m offset multiplier carry position tier base with
 |None=>None|Some(next,after)=>natMadModel fuel after offset length multiplier next(add position(W 1))tier base end
 else Some(carry,m)
end.
Local Opaque word byte U W B UB add sub mul evalBin.
Theorem nat_mad_iteration p k s signal final:step p k natMadIteration s=Ok(signal,final)->
 signal=Normal /\locals final 0=locals s 0 /\locals final 1=locals s 1 /\locals final 2=locals s 2 /\
 locals final 4=add(locals s 4)(W 1) /\locals final 7=locals s 7 /\locals final 8=locals s 8 /\
 natMadNext(heap s)(locals s 0)(locals s 2)(locals s 3)(locals s 4)(locals s 7)(locals s 8)=Some(locals final 3,heap final).
Proof.
 intro Run;cbn[natMadIteration step evalE evalArgs evalCmp bind]in Run;unfold ld64 in Run.
 destruct(getZ(words(heap s)(tierA 0(poolTier(add(locals s 0)(locals s 4)))))(U(poolIndex(add(locals s 0)(locals s 4)))))as[x|]eqn:Read.
 all:unfold poolTier,poolIndex in Read;change(add(locals s 0)(locals s 4))with(evalBin BAdd(locals s 0)(locals s 4))in Read;rewrite Read in Run.
 all:cbn[checked bind mapResult step evalE evalArgs evalCmp heap setLoc locals Nat.eqb]in Run;try discriminate.
 destruct(bound(evalBin BAdd(locals s 8)(locals s 4))(words(heap s)(tierA 0(locals s 7))))eqn:Bound;
 cbn[bind step evalE setHeap setLoc locals heap Nat.eqb]in Run;[|discriminate].
 injection Run as Signal Final;subst signal final;repeat split;try reflexivity.
 unfold natMadNext,poolTier,poolIndex;change(add(locals s 0)(locals s 4))with(evalBin BAdd(locals s 0)(locals s 4));rewrite Read;change(add(locals s 8)(locals s 4))with(evalBin BAdd(locals s 8)(locals s 4));rewrite Bound;reflexivity.
Qed.
Theorem nat_mad_loop p:forall fuel s signal final,exec p fuel natMadLoop s=Ok(signal,final)->
 signal=Normal /\locals final 0=locals s 0 /\locals final 1=locals s 1 /\locals final 2=locals s 2 /\
 locals final 7=locals s 7 /\locals final 8=locals s 8 /\
 natMadModel fuel(heap s)(locals s 0)(locals s 1)(locals s 2)(locals s 3)(locals s 4)(locals s 7)(locals s 8)=Some(locals final 3,heap final).
Proof.
 induction fuel as[|fuel IH];intros s signal final Run;[discriminate|].
 change(step p(exec p fuel)natMadLoop s=Ok(signal,final))in Run.
 cbn[natMadLoop step evalC evalE evalCmp bind]in Run;cbn[natMadModel].
 destruct(U(locals s 4)<?U(locals s 1))eqn:More;cbn[bind]in Run.
 - destruct(step p(exec p fuel)natMadIteration s)as[[sig middle]|error]eqn:Iteration;cbn[bind]in Run;[|discriminate].
   destruct(nat_mad_iteration p(exec p fuel)s sig middle Iteration)as(Normal & Offset & Length & Mult & Position & Tier & Base & Next).
   subst sig;cbn[bind]in Run;change(exec p fuel natMadLoop middle=Ok(signal,final))in Run;rewrite Next.
   destruct(IH _ _ _ Run)as(Normal & Offset' & Length' & Mult' & Tier' & Base' & Model).
   rewrite Offset,Length,Mult,Position,Tier,Base in Model.
   split;[exact Normal|split;[now rewrite Offset',Offset|split;[now rewrite Length',Length|split;[now rewrite Mult',Mult|split;[now rewrite Tier',Tier|split;[now rewrite Base',Base|exact Model]]]]]].
 - injection Run as Signal Final;subst signal final;repeat split;reflexivity.
Qed.
End AguaLFrontNatMadModel.
Print Assumptions AguaLFrontNatMadModel.nat_mad_loop.
