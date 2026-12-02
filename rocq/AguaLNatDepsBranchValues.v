(** Actual allocation changes local17 only. The literal dependency lists
    exclude that local, so the written names are the dispatch input names. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecord
 AguaLArenaNameStores AguaLFrontNameMeaning AguaLIwAlloc AguaLPinVectorWrites
 AguaLPinVectorMeaning AguaLHoistFrame AguaLAllocatedPinVector AguaLNatDepsBranch.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecord
 AguaLArenaNameStores AguaLFrontNameMeaning AguaLIwAlloc AguaLPinVectorWrites
 AguaLPinVectorMeaning AguaLNatDepsBranch.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLNatDepsBranchValues.
Theorem input_values indices s base m:
 Forall(fun index=>index<>17%nat)indices->
 map(locals(entered s base m))indices=map(locals s)indices.
Proof.
 intro Distinct;induction Distinct as[|index indices Other Tail IH];[reflexivity|].
 cbn[map];rewrite IH;unfold entered;cbn[setLocs setLoc locals hd tl].
 rewrite(proj2(Nat.eqb_neq index 17)Other);reflexivity.
Qed.
Theorem named graph p fuel allocName indices names s signal final:
 lookup p allocName=Some exactIwAlloc->
 NameStores graph(heap s)->Forall(fun index=>index<>17%nat)indices->
 Forall2(FrontNameMeaning(heap s))(map(locals s)indices)names->
 U(count indices)=Z.of_nat(List.length indices)->
 step p(exec p fuel)(branch allocName indices)s=Ok(signal,final)->
 exists base,base=readWord(heap s)(tier0 1)(W 200)/\
 signal=Returned[base;count indices]/\U base+U(count indices)<wordModulus/\
 NamedVector(heap final)base names/\AguaLHoistFrame.HoistFrame(heap s)(heap final)/\
 readWord(heap final)(tier0 1)(W 200)=add base(count indices)/\
 words(heap final)(tier0 128)=words(heap s)(tier0 128).
Proof.
 intros Lookup Stores Distinct Related Count Run.
 destruct(AguaLNatDepsBranch.execution p fuel allocName indices s signal final Lookup Run)
  as(base & after & Base & Signal & Final & Room & NoWrap & Header & Written).
 rewrite(input_values indices s base(iwAllocMemory(heap s)base(count indices))Distinct)in Written.
 subst final;cbn[heap].
 exists base;split;[exact Base|split;[exact Signal|split;[exact NoWrap|split]]].
 - apply(AguaLAllocatedPinVector.named graph(heap s)base(count indices)(map(locals s)indices)names after
     Stores Related Written).
   + rewrite map_length;exact Count.
   + exact NoWrap.
 - split;[exact(AguaLAllocatedPinVector.frame _ _ _ _ _ Written)|split].
   + exact(AguaLAllocatedPinVector.frontier _ _ _ _ _ Written Header).
   + rewrite(AguaLPinVectorWrites.other _ _ _ _ _(tier0 128)Written ltac:(discriminate)).
     unfold iwAllocMemory;apply words_set64_other;discriminate.
Qed.
End AguaLNatDepsBranchValues.
Print Assumptions AguaLNatDepsBranchValues.named.
