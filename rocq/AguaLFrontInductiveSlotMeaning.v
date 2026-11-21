(** Typed inductive field routing retains common CV fields, all metadata,
    optional constructor fields, reduction rules and block list kinds. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words ScanTypes AguaLFrontKeyOracle AguaLFrontInductiveSlotCode.
Import ListNotations X64Words ScanTypes AguaLFrontKeyOracle AguaLFrontInductiveSlotCode.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveSlotMeaning.
Inductive InductiveObjectKind:=InductiveType|InductiveConstructor|InductiveRecursor|InductiveRule|InductiveBlock.
Definition inductiveObjectCode kind:nat:=match kind with
 |InductiveType=>0|InductiveConstructor=>1|InductiveRecursor=>2|InductiveRule=>3|InductiveBlock=>4 end.
Definition indirectCV kind:=match kind with InductiveType|InductiveConstructor|InductiveRecursor=>true|_=>false end.
Definition inductiveSlot kind key:nat*nat*nat:=
 match key with
 |kName=>if indirectCV kind then(1,0,0)else(0,0,0)
 |kType=>if indirectCV kind then(1,2,0)else(0,0,0)
 |kLevelParams=>if indirectCV kind then(3,1,0)else(0,0,0)
 |_=>match kind with
 |InductiveType=>match key with
   |kAll=>(4,0,0)|kCtors=>(5,3,0)|kIsRec=>(2,5,0)|kIsReflexive=>(2,6,0)|kIsUnsafe=>(2,7,0)
   |kNumIndices=>(1,8,0)|kNumNested=>(1,9,0)|kNumParams=>(1,10,0)|_=>(0,0,0)end
 |InductiveConstructor=>match key with
   |kCidx=>(6,6,0)|kInduct=>(6,8,0)|kIsUnsafe=>(2,3,0)|kNumFields=>(1,4,0)|kNumParams=>(1,5,0)|_=>(0,0,0)end
 |InductiveRecursor=>match key with
   |kAll=>(4,0,0)|kIsUnsafe=>(2,3,0)|kK=>(2,4,0)|kNumIndices=>(1,5,0)|kNumMinors=>(1,6,0)
   |kNumMotives=>(1,7,0)|kNumParams=>(1,8,0)|kRules=>(7,9,3)|_=>(0,0,0)end
 |InductiveRule=>match key with |kCtor=>(1,0,0)|kNfields=>(1,1,0)|kRhs=>(1,2,0)|_=>(0,0,0)end
 |InductiveBlock=>match key with
   |kAll=>(4,0,0)|kIsUnsafe=>(8,0,0)|kTypes=>(7,0,0)|kCtors=>(7,2,1)|kRecs=>(7,4,2)|_=>(0,0,0)end
 end end.
Definition inductiveSlotWords kind key:=let '(reader,offset,element):=inductiveSlot kind key in
 [W(Z.of_nat reader);W(Z.of_nat offset);W(Z.of_nat element)].
Theorem inductive_slot_meaning kind key:
 indSlotValues(W(Z.of_nat(inductiveObjectCode kind)))(W(Z.of_nat(keyCode key)))=inductiveSlotWords kind key.
Proof. destruct kind,key;vm_compute;reflexivity. Qed.
End AguaLFrontInductiveSlotMeaning.
Print Assumptions AguaLFrontInductiveSlotMeaning.inductive_slot_meaning.
