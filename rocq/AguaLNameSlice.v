(** The original seven/eight-name list allocators: one checked allocation,
    the exact first-address store, positive-offset stores and two-word return. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLIwAlloc AguaLPinVectorWrites
 AguaLNameSliceStores.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLIwAlloc AguaLPinVectorWrites.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLNameSlice.
Definition count(indices:list nat):=W(Z.of_nat(List.length indices)).
Definition entered target s base m:=setLocs(State m(locals s))[target][base].
Definition body allocName target indices:=Seq(Call[target]allocName[Const(count indices)])
 (AguaLNameSliceStores.stores target indices(Return[Var target;Const(count indices)])).
Local Opaque U W add readWord set64 invoke exec.
Theorem execution p fuel allocName target indices s signal final:
 lookup p allocName=Some exactIwAlloc->
 step p(exec p fuel)(body allocName target indices)s=Ok(signal,final)->
 exists base after,
 base=readWord(heap s)(tier0 1)(W 200)/\signal=Returned[base;count indices]/\
 final=State after(locals(entered target s base(iwAllocMemory(heap s)base(count indices))))/\
 U base+U(count indices)<=Z.of_nat(List.length(words(heap s)(tier0 200)))/\
 U base+U(count indices)<wordModulus/\bound(W 200)(words(heap s)(tier0 1))=true/\
 Writes base 0(map(locals(entered target s base(iwAllocMemory(heap s)base(count indices))))indices)
  (iwAllocMemory(heap s)base(count indices))after.
Proof.
 intros Lookup Run;cbn[body step evalArgs evalE bind]in Run.
 destruct(invoke p(exec p fuel)allocName[count indices]s)as[[returned middle]|failure]eqn:Call;
  cbn[bind]in Run;[|discriminate].
 destruct(iw_alloc_execution p fuel allocName s(count indices)returned middle Lookup Call)
  as[base[Values[Base[Middle[Room[NoWrap Header]]]]]];subst returned middle.
 change(step p(exec p fuel)(AguaLNameSliceStores.stores target indices(Return[Var target;Const(count indices)]))
  (entered target s base(iwAllocMemory(heap s)base(count indices)))=Ok(signal,final))in Run.
 destruct(AguaLNameSliceStores.execution p(exec p fuel)target indices(Return[Var target;Const(count indices)])
  (entered target s base(iwAllocMemory(heap s)base(count indices)))signal final Run)
  as[after[Written Tail]].
 cbn[step evalArgs evalE bind entered setLocs setLoc heap locals hd tl]in Tail;rewrite Nat.eqb_refl in Tail.
 injection Tail as Signal Final.
 cbn[entered setLocs setLoc heap locals hd tl]in Written;rewrite Nat.eqb_refl in Written.
 exists base,after;split;[exact Base|split;[symmetry;exact Signal|split;[symmetry;exact Final|]]].
 exact(conj Room(conj NoWrap(conj Header Written))).
Qed.
Theorem input_values target indices s base m:
 Forall(fun index=>index<>target)indices->
 map(locals(entered target s base m))indices=map(locals s)indices.
Proof.
 intro Distinct;induction Distinct as[|index indices Other Tail IH];[reflexivity|].
 cbn[map];rewrite IH;unfold entered;cbn[setLocs setLoc locals hd tl].
 rewrite(proj2(Nat.eqb_neq index target)Other);reflexivity.
Qed.
End AguaLNameSlice.
Print Assumptions AguaLNameSlice.execution.
