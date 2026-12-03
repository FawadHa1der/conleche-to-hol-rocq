(** Literal pinned nnum_find entry point. These statements instantiate the
    actual source-program lookup; they retain the full numeric word and the
    real probe bound. The allocating intern_nnum and its AM wrapper are not
    claimed by this finder-only checkpoint. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaGrowHash AguaLArenaNameStores AguaLArenaNameMemorySyntax
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations AguaLArenaTypedNameProjection
 AguaLArenaTypedNameDenotation AguaLArenaTypedNameWF AguaLTypedNameNumberFind
 AguaCheckerSourceProgram AguaCheckerNumberFind.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaGrowHash AguaLArenaNameStores AguaLArenaNameMemorySyntax
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations AguaLArenaTypedNameProjection
 AguaLArenaTypedNameDenotation AguaLArenaTypedNameWF AguaLTypedNameNumberFind.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLTypedNameNumberLoaded.
Local Opaque AguaCheckerSourceProgram.

Theorem nnum_find hashes st rank fuel s scratch pre num values final :
 NWFAt hashes st rank -> NStoreNumbersFit st -> NameStores(nStoreGraph st)(heap s) ->
 U pre<hmodulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nnum_find"
  [numberPhysicalTier scratch;pre;num;fnvPair pre num]s=Ok(values,final) ->
 final=s /\ TypedNumberFindResult st scratch(@decode NameKind pre)num values.
Proof.
 intros WF Fits Stores Pre Run.
 exact(number_find_actual_raw hashes st rank AguaCheckerSourceProgram fuel "nnum_find" s scratch
  pre num values final WF Fits Stores Pre checker_nnum_find_lookup Run).
Qed.

Theorem nnum_find_hit hashes st rank fuel s scratch parent num i j d final :
 NWFAt hashes st rank -> NStoreNumbersFit st -> NameStores(nStoreGraph st)(heap s) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"nnum_find"
  [numberPhysicalTier scratch;encode parent;num;fnvPair(encode parent)num]s=Ok([W 1;i;j;d],final) ->
 let value:=makeHandle(constructorSchema CNum)(numberPhysicalTier scratch)i in
 let h:=@decode NameKind value in
 final=s /\ U i<nodeCapacity(constructorSchema CNum) /\ value=encode h /\
 nStoreView st h=Some(NNumber parent(Z.to_nat(U num))) /\
 nStoreDerived st h=nStoreDerOfView hashes st(NNumber parent(Z.to_nat(U num))) /\
 nDenote st h=option_map(fun q=>Syntax.NNum q(Z.to_nat(U num)))(nDenote st parent) /\
 denoteMemorySyntaxName(heap final)(Datatypes.S(nNodeCount st))value=
  option_map(fun q=>Syntax.NNum q(Z.to_nat(U num)))(nDenote st parent) /\
 exists semanticName,nDenote st h=Some semanticName.
Proof.
 intros WF Fits Stores Run.
 exact(number_find_hit_semantics hashes st rank AguaCheckerSourceProgram fuel "nnum_find" s scratch
  parent num i j d final WF Fits Stores checker_nnum_find_lookup Run).
Qed.

End AguaLTypedNameNumberLoaded.
Print Assumptions AguaLTypedNameNumberLoaded.nnum_find.
Print Assumptions AguaLTypedNameNumberLoaded.nnum_find_hit.
