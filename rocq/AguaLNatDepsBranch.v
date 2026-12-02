(** One original nat_op_deps branch: allocate exactly its literal list size,
    write selected caller-local names, and return the slice pointer/count. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLIwAlloc AguaLPinVectorWrites AguaLIndexedPinStores.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLIwAlloc AguaLPinVectorWrites.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLNatDepsBranch.
Definition count(indices:list nat):=W(Z.of_nat(List.length indices)).
Definition entered s base m:=setLocs(State m(locals s))[17%nat][base].
Definition branch allocName indices:=Seq(Call[17%nat]allocName[Const(count indices)])
 (AguaLIndexedPinStores.stores 17 0 indices(Return[Var 17;Const(count indices)])).
Local Opaque U W add readWord set64 invoke exec.
Theorem returns p k allocName indices s signal final:
 step p k(branch allocName indices)s=Ok(signal,final)->exists values,signal=Returned values.
Proof.
 intro Run;cbn[branch step evalArgs evalE bind]in Run.
 destruct(invoke p k allocName[count indices]s)as[[returned middle]|failure]eqn:Call;cbn[bind]in Run;[|discriminate].
 destruct(AguaLIndexedPinStores.execution p k 17 0 indices(Return[Var 17;Const(count indices)])
  (setLocs middle[17%nat]returned)signal final Run)as[after[Written Tail]].
 cbn[step evalArgs evalE bind heap locals]in Tail;injection Tail as Signal Final.
 eexists;symmetry;exact Signal.
Qed.
Theorem execution p fuel allocName indices s signal final:
 lookup p allocName=Some exactIwAlloc->
 step p(exec p fuel)(branch allocName indices)s=Ok(signal,final)->
 exists base after,
 base=readWord(heap s)(tier0 1)(W 200)/\
 signal=Returned[base;count indices]/\
 final=State after(locals(entered s base(iwAllocMemory(heap s)base(count indices))))/\
 U base+U(count indices)<=Z.of_nat(List.length(words(heap s)(tier0 200)))/\
 U base+U(count indices)<wordModulus/\bound(W 200)(words(heap s)(tier0 1))=true/\
 Writes base 0(map(locals(entered s base(iwAllocMemory(heap s)base(count indices))))indices)
  (iwAllocMemory(heap s)base(count indices))after.
Proof.
 intros Lookup Run;cbn[branch step evalArgs evalE bind]in Run.
 destruct(invoke p(exec p fuel)allocName[count indices]s)as[[returned middle]|failure]eqn:Call;cbn[bind]in Run;[|discriminate].
 destruct(iw_alloc_execution p fuel allocName s(count indices)returned middle Lookup Call)
  as[base[Values[Base[Middle[Room[NoWrap Header]]]]]];subst returned middle.
 change(step p(exec p fuel)(AguaLIndexedPinStores.stores 17 0 indices(Return[Var 17;Const(count indices)]))
  (entered s base(iwAllocMemory(heap s)base(count indices)))=Ok(signal,final))in Run.
 destruct(AguaLIndexedPinStores.execution p(exec p fuel)17 0 indices(Return[Var 17;Const(count indices)])
  (entered s base(iwAllocMemory(heap s)base(count indices)))signal final Run)
  as[after[Written Tail]].
 cbn[step evalArgs evalE bind entered setLocs setLoc heap locals hd tl Nat.eqb]in Tail.
 injection Tail as Signal Final.
 exists base,after;split;[exact Base|split;[symmetry;exact Signal|split;[symmetry;exact Final|]]].
 exact(conj Room(conj NoWrap(conj Header Written))).
Qed.
End AguaLNatDepsBranch.
Print Assumptions AguaLNatDepsBranch.execution.
