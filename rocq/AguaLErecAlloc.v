(** The actual environment-record allocator: two capacity tests and one
    CTL[129] store. Successful execution supplies the tests and store bound. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words.
From ConLeche Require Import X64CompilerBin.
From ConLeche Require Import AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLErecAlloc.
Definition allocBody:=
 Seq(Assign 1(Ld64 1(Const(W 129))))
 (Seq(Ite(Compare Ult(Len64 136)(Var 1))(Stop(Const(W 0)))Skip)
 (Seq(Ite(Compare Ult(Binary BSub(Len64 136)(Var 1))(Var 0))(Stop(Const(W 0)))Skip)
 (Seq(St64 1(Const(W 129))(Binary BAdd(Var 1)(Var 0)))
 (Return[Var 1])))).
Definition allocFunction:=FunDecl 1 2 allocBody.
Definition allocated m base size:=set64 m(tier0 1)(W 129)(add base size).
Local Opaque U W word byte add sub len64 ld64 set64 bound.
Theorem execution p fuel name s size values final:
 lookup p name=Some allocFunction->
 invoke p(exec p fuel)name[size]s=Ok(values,final)->
 locals final=locals s/\exists base,
 values=[base]/\ld64(heap s)(tier0 1)(W 129)=Ok base/\
 U base<=U(len64(heap s)(tier0 136))/\
 U size<=U(sub(len64(heap s)(tier0 136))base)/\
 bound(W 129)(words(heap s)(tier0 1))=true/\
 heap final=allocated(heap s)base size.
Proof.
 intros Lookup Run;destruct fuel as[|fuel];[unfold invoke in Run;rewrite Lookup in Run;discriminate|].
 unfold invoke in Run;rewrite Lookup in Run.
 cbn[allocFunction body exec allocBody step evalC evalE evalCmp evalArgs bind locals localsInit nth heap setLoc setHeap Nat.eqb]in Run.
 destruct(ld64(heap s)(tier0 1)(W 129))as[base|error]eqn:Load;
  cbn[bind heap locals setLoc localsInit nth Nat.eqb]in Run;[|discriminate].
 destruct(U(len64(heap s)(tier0 136))<?U base)eqn:BaseRoom;
  cbn[bind heap locals setLoc localsInit nth Nat.eqb]in Run;[discriminate|].
 change(evalBin BSub(len64(heap s)(tier0 136))base)with(sub(len64(heap s)(tier0 136))base)in Run.
 destruct(U(sub(len64(heap s)(tier0 136))base)<?U size)eqn:SizeRoom;
  cbn[bind heap locals setLoc localsInit nth Nat.eqb]in Run;[discriminate|].
 change(evalBin BAdd base size)with(add base size)in Run.
 destruct(bound(W 129)(words(heap s)(tier0 1)))eqn:HeaderRoom;
  cbn[bind heap locals setHeap setLoc localsInit nth Nat.eqb]in Run;[|discriminate].
 injection Run as Values Final;subst values final.
 split;[reflexivity|exists base].
 split;[reflexivity|split;[reflexivity|split;[apply Z.ltb_ge;exact BaseRoom|
 split;[apply Z.ltb_ge;exact SizeRoom|split;reflexivity]]]].
Qed.
End AguaLErecAlloc.
Print Assumptions AguaLErecAlloc.execution.
