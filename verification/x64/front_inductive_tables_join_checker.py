#!/usr/bin/env python3
"""Join all three actual installation traversals into the complete source block table."""
import argparse
from pathlib import Path
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax Frontend ScanTypes ExportC X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState AguaLFrontUtf8State
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentExtension
 AguaLFrontInductiveOrderResult AguaLFrontInductiveRecLimits AguaLFrontInductiveInstallState AguaLFrontInductiveInstallSegments
 AguaLFrontInductiveInstallRange AguaLFrontInductiveInstallExtension AguaLFrontInductiveInstallMap AguaLFrontInductiveInstallSource
 AguaLFrontInductiveInstallVectorsJoin AguaLFrontInductiveCtorCheckArithmetic
 AguaCheckerSourceProgram AguaCheckerFrontInductiveInstallSemantics.
Import ListNotations ScanTypes X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState AguaLFrontUtf8State
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentExtension
 AguaLFrontInductiveOrderResult AguaLFrontInductiveRecLimits AguaLFrontInductiveInstallState AguaLFrontInductiveInstallSegments
 AguaLFrontInductiveInstallRange AguaLFrontInductiveInstallExtension AguaLFrontInductiveInstallMap AguaLFrontInductiveInstallSource
 AguaLFrontInductiveInstallVectorsJoin AguaLFrontInductiveCtorCheckArithmetic.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_tables_join names levels lists graph persistent scratch fuel s destination typeBase types ctorBase ctors orderBase pointers ordered recBase recs params
 typeValues typed ctorValues ctored recValues reced handles nameHandles levelHandles raw rich:
 InstallationInputs names levels lists graph persistent scratch handles nameHandles levelHandles raw typeBase types ctorBase ctors orderBase pointers recBase recs(heap s)->
 Utf8State raw rich->Forall2(CtorPointer ctorBase ctors)pointers ordered->Forall RecLimits recs->
 Z.of_nat(List.length types+List.length ordered+List.length recs)<wordModulus->
 PermanentOwned(heap s)destination(W(Z.of_nat(List.length types+List.length ordered+List.length recs)))->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"inst_types"[destination;typeBase;W(Z.of_nat(List.length types));W 0]s=Ok(typeValues,typed)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"inst_ctors"[add destination(W(Z.of_nat(List.length types)));orderBase;W(Z.of_nat(List.length ordered));W 0](setLocs typed[8%nat]typeValues)=Ok(ctorValues,ctored)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"inst_recs"[add(add destination(W(Z.of_nat(List.length types))))(W(Z.of_nat(List.length ordered)));recBase;W(Z.of_nat(List.length recs));W 0](setLocs ctored[8%nat]ctorValues)=Ok(recValues,reced)->
 InstallationInputs names levels lists graph persistent scratch handles nameHandles levelHandles raw typeBase types ctorBase ctors orderBase pointers recBase recs(heap reced)/\
 PermanentExtension(heap s)(heap reced)destination(W(Z.of_nat(List.length types+List.length ordered+List.length recs)))/\
 exists infos,ExportC.indBlockOf(ExportC.stateLk rich)types ordered recs params=inr(DeclInd infos params)/\
 List.length infos=(List.length types+List.length ordered+List.length recs)%nat/\
 PermanentInfoVector levels(heap reced)(U destination+Z.of_nat(List.length types+List.length ordered+List.length recs))destination infos.
Proof.
 intros Inputs Utf8 Pointers Limits TotalBound Whole TypesCall CtorsCall RecsCall.
 set(lower:=U destination+Z.of_nat(List.length types+List.length ordered+List.length recs)).
 assert(TotalWord:U(W(Z.of_nat(List.length types+List.length ordered+List.length recs)))=Z.of_nat(List.length types+List.length ordered+List.length recs))by(rewrite U_W,Z.mod_small;[reflexivity|lia]).
 assert(TypeWord:U(W(Z.of_nat(List.length types)))=Z.of_nat(List.length types))by(rewrite U_W,Z.mod_small;[reflexivity|lia]).
 assert(CtorWord:U(W(Z.of_nat(List.length ordered)))=Z.of_nat(List.length ordered))by(rewrite U_W,Z.mod_small;[reflexivity|lia]).
 assert(RecWord:U(W(Z.of_nat(List.length recs)))=Z.of_nat(List.length recs))by(rewrite U_W,Z.mod_small;[reflexivity|lia]).
 assert(PrefixWord:U(W(Z.of_nat(List.length types+List.length ordered)))=Z.of_nat(List.length types+List.length ordered))by(rewrite U_W,Z.mod_small;[reflexivity|lia]).
 destruct(permanent_closed_subblock(heap s)destination(W(Z.of_nat(List.length types+List.length ordered+List.length recs)))(W 0)(W(Z.of_nat(List.length types)))Whole ltac:(change(U(W 0))with 0;rewrite TypeWord,TotalWord;lia))as[_ TypeOwned];rewrite add_zero in TypeOwned.
 pose proof Inputs as Initial;destruct Initial as[Source0 Types0 Ctors0 Order0 Recs0 Bytes0].
 destruct(checker_inst_types_installed names levels lists graph persistent scratch fuel s destination typeBase types lower typeValues typed handles nameHandles levelHandles raw rich Source0 Utf8 Bytes0 Types0 ltac:(lia)TypeOwned
 ltac:(unfold lower;rewrite TypeWord;pose proof(proj2(proj2 Whole))as Span;rewrite TotalWord in Span;lia)TypesCall)
 as(TypeReturned&TypeLocals&TypeSource&Types1&TypeFrame&typeInfos&TypeMap&TypeLength&TypeMeaning).
 pose proof(installation_inputs_frame names levels lists graph persistent scratch handles nameHandles levelHandles raw typeBase types ctorBase ctors orderBase pointers recBase recs _ _(install_range_words _ _ _ _ _ TypeFrame)Inputs)as Inputs1.
 assert(Whole1:PermanentOwned(heap typed)destination(W(Z.of_nat(List.length types+List.length ordered+List.length recs)))).
 { eapply permanent_owned_growth;[exact Whole|exact(proj1(install_range_owned _ _ _ _ _ TypeFrame))|exact(install_range_growth _ _ _ _ _ TypeFrame)]. }
 destruct(permanent_closed_subblock(heap typed)destination(W(Z.of_nat(List.length types+List.length ordered+List.length recs)))(W(Z.of_nat(List.length types)))(W(Z.of_nat(List.length ordered)))Whole1 ltac:(rewrite TypeWord,CtorWord,TotalWord;lia))as[CtorAddress CtorOwned];rewrite TypeWord in CtorAddress.
 pose proof Inputs1 as First;destruct First as[Source1 TypeInput1 CtorInput1 OrderInput1 RecInput1 Bytes1].
 destruct(checker_inst_ctors_installed names levels lists graph persistent scratch fuel(setLocs typed[8%nat]typeValues)(add destination(W(Z.of_nat(List.length types))))orderBase ctorBase ctors pointers ordered lower ctorValues ctored handles nameHandles levelHandles raw rich Source1 Utf8 Bytes1 CtorInput1 OrderInput1 Pointers ltac:(lia)CtorOwned
 ltac:(unfold lower;rewrite CtorAddress,CtorWord;pose proof(proj2(proj2 Whole1))as Span;rewrite TotalWord in Span;cbn[heap setLocs setLoc];lia)CtorsCall)
 as(CtorReturned&CtorLocals&CtorSource&Ctors2&Order2&CtorFrame&ctorInfos&CtorMap&CtorLength&CtorMeaning).
 pose proof(installation_inputs_frame names levels lists graph persistent scratch handles nameHandles levelHandles raw typeBase types ctorBase ctors orderBase pointers recBase recs _ _(install_range_words _ _ _ _ _ CtorFrame)Inputs1)as Inputs2.
 assert(Whole2:PermanentOwned(heap ctored)destination(W(Z.of_nat(List.length types+List.length ordered+List.length recs)))).
 { eapply permanent_owned_growth;[exact Whole1|exact(proj1(install_range_owned _ _ _ _ _ CtorFrame))|exact(install_range_growth _ _ _ _ _ CtorFrame)]. }
 destruct(permanent_closed_subblock(heap ctored)destination(W(Z.of_nat(List.length types+List.length ordered+List.length recs)))(W(Z.of_nat(List.length types+List.length ordered)))(W(Z.of_nat(List.length recs)))Whole2 ltac:(rewrite PrefixWord,RecWord,TotalWord;lia))as[RecAddress RecOwned];rewrite PrefixWord in RecAddress.
 assert(RecPointer:add(add destination(W(Z.of_nat(List.length types))))(W(Z.of_nat(List.length ordered)))=add destination(W(Z.of_nat(List.length types+List.length ordered)))).
 { rewrite add_assoc,natural_words_add;reflexivity. }
 rewrite RecPointer in RecsCall.
 pose proof Inputs2 as Second;destruct Second as[Source2 TypeInput2 CtorInput2 OrderInput2 RecInput2 Bytes2].
 destruct(checker_inst_recs_installed names levels lists graph persistent scratch fuel(setLocs ctored[8%nat]ctorValues)(add destination(W(Z.of_nat(List.length types+List.length ordered))))recBase recs lower recValues reced handles nameHandles levelHandles raw rich Source2 Utf8 Bytes2 RecInput2 Limits ltac:(lia)RecOwned
 ltac:(unfold lower;rewrite RecAddress,RecWord;pose proof(proj2(proj2 Whole2))as Span;rewrite TotalWord in Span;cbn[heap setLocs setLoc];lia)RecsCall)
 as(RecReturned&RecLocals&RecSource&Recs3&RecFrame&recInfos&RecMap&RecLength&RecMeaning).
 pose proof(installation_inputs_frame names levels lists graph persistent scratch handles nameHandles levelHandles raw typeBase types ctorBase ctors orderBase pointers recBase recs _ _(install_range_words _ _ _ _ _ RecFrame)Inputs2)as Inputs3.
 assert(FullType:PermanentExtension(heap s)(heap typed)destination(W(Z.of_nat(List.length types+List.length ordered+List.length recs)))).
 { eapply permanent_extension_widen;[exact Whole|exact(install_range_extension _ _ _ _ _ TypeFrame)|lia|rewrite TypeWord,TotalWord;lia]. }
 assert(FullCtor:PermanentExtension(heap typed)(heap ctored)destination(W(Z.of_nat(List.length types+List.length ordered+List.length recs)))).
 { eapply permanent_extension_widen;[exact Whole1|exact(install_range_extension _ _ _ _ _ CtorFrame)|rewrite CtorAddress;lia|rewrite CtorAddress,CtorWord,TotalWord;lia]. }
 assert(FullRec:PermanentExtension(heap ctored)(heap reced)destination(W(Z.of_nat(List.length types+List.length ordered+List.length recs)))).
 { eapply permanent_extension_widen;[exact Whole2|exact(install_range_extension _ _ _ _ _ RecFrame)|rewrite RecAddress;lia|rewrite RecAddress,RecWord,TotalWord;lia]. }
 split;[exact Inputs3|split].
 - eapply permanent_extension_trans;[exact FullType|eapply permanent_extension_trans;[exact FullCtor|exact FullRec]].
 - exists(typeInfos++ctorInfos++recInfos)%list;split.
   + apply installed_block_source;assumption.
   + split;[rewrite !length_app,TypeLength,CtorLength,RecLength;lia|].
     eapply installed_vectors_join;[exact TypeSource|exact CtorSource|exact RecSource| | | | | |exact TypeMeaning| |].
     * rewrite TypeLength,CtorLength,RecLength;exact TotalBound.
     * rewrite TypeLength,CtorLength,RecLength;exact Whole1.
     * rewrite TypeLength,CtorLength,RecLength;unfold lower;lia.
     * rewrite TypeLength,CtorLength;exact(install_range_extension _ _ _ _ _ CtorFrame).
     * rewrite TypeLength,CtorLength,RecLength;exact(install_range_extension _ _ _ _ _ RecFrame).
     * rewrite TypeLength;exact CtorMeaning.
     * rewrite TypeLength,CtorLength;exact RecMeaning.
Qed.
Print Assumptions checker_inductive_tables_join.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveTablesJoin.v').write_text(TEXT)
 print('Generated complete actual three-traversal source block and physical table joining.')
if __name__=='__main__':main()
