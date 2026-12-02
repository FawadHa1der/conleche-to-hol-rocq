From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import Syntax CoreNative SourceTrustStage X64Words AguaL AguaLArenaMemory
 AguaLArenaNameGraph AguaLArenaNameStores AguaLFrontNameMeaning AguaLRomNamesPins
 AguaLRomNamesRange AguaLPinInCode AguaLPinInMeaning AguaCheckerReservedNameValues
 AguaCheckerSourceProgram AguaCheckerSourcePart040.
Import ListNotations X64Words AguaL AguaLArenaNameGraph AguaLArenaNameStores
 AguaLFrontNameMeaning AguaLRomNamesPins AguaLPinInCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_pin_in_definition:AguaCheckerSourceFn1295=exactPinIn.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_pin_in_lookup:lookup AguaCheckerSourceProgram "pin_in"=Some exactPinIn.
Proof. rewrite <-checker_pin_in_definition;vm_compute;reflexivity. Qed.
Theorem checker_nat_install_pin_names:
 firstn 15(skipn 14 checkerReservedPrimaryNames)=List.app CoreNative.CoreNative.natOpNames CoreNative.CoreNative.natDivModNames.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_reduce_install_pin_names:
 firstn 2(skipn 43 checkerReservedPrimaryNames)=SourceTrustStage.SourceTrustStage.reduceOpNames.
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_pin_in_nat before graph fuel s key name values final:
 NameStores graph before->nameScratchOpen graph=false->FrontNameMeaning before key name->
 NamesPinned before(W 1)checkerReservedPrimaryNames->
 (forall index,AguaLArenaMemory.AguaLArenaMemory.readWord(heap s)(tier0 128)index=AguaLArenaMemory.AguaLArenaMemory.readWord before(tier0 128)index)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"pin_in"[key;W 15;W 30]s=Ok(values,final)->
 final=s/\values=[if orb(Syntax.Name_mem name CoreNative.CoreNative.natOpNames)
   (Syntax.Name_mem name CoreNative.CoreNative.natDivModNames)then W 1 else W 0].
Proof.
 intros Stores Closed Key Pins PinReads Run.
 pose proof(AguaLRomNamesRange.slice before(W 1)checkerReservedPrimaryNames 14 15 Pins)as Slice.
 rewrite checker_nat_install_pin_names in Slice.
 change(NamesPinned before(W 15)(List.app CoreNative.CoreNative.natOpNames CoreNative.CoreNative.natDivModNames))in Slice.
 destruct(AguaLPinInMeaning.execution_from AguaCheckerSourceProgram fuel checker_pin_in_lookup before graph s key name(W 15)(W 30)
  (List.app CoreNative.CoreNative.natOpNames CoreNative.CoreNative.natDivModNames)values final Stores Closed Key Slice PinReads
  ltac:(vm_compute;reflexivity)Run)as[Final Values].
 rewrite AguaLRomNamesRange.member_append in Values;split;assumption.
Qed.
Theorem checker_pin_in_reduce before graph fuel s key name values final:
 NameStores graph before->nameScratchOpen graph=false->FrontNameMeaning before key name->
 NamesPinned before(W 1)checkerReservedPrimaryNames->
 (forall index,AguaLArenaMemory.AguaLArenaMemory.readWord(heap s)(tier0 128)index=AguaLArenaMemory.AguaLArenaMemory.readWord before(tier0 128)index)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"pin_in"[key;W 44;W 46]s=Ok(values,final)->
 final=s/\values=[if Syntax.Name_mem name SourceTrustStage.SourceTrustStage.reduceOpNames then W 1 else W 0].
Proof.
 intros Stores Closed Key Pins PinReads Run.
 pose proof(AguaLRomNamesRange.slice before(W 1)checkerReservedPrimaryNames 43 2 Pins)as Slice.
 rewrite checker_reduce_install_pin_names in Slice.
 change(NamesPinned before(W 44)SourceTrustStage.SourceTrustStage.reduceOpNames)in Slice.
 exact(AguaLPinInMeaning.execution_from AguaCheckerSourceProgram fuel checker_pin_in_lookup before graph s key name(W 44)(W 46)
  SourceTrustStage.SourceTrustStage.reduceOpNames values final Stores Closed Key Slice PinReads ltac:(vm_compute;reflexivity)Run).
Qed.
Print Assumptions checker_pin_in_nat.
Print Assumptions checker_pin_in_reduce.
