#!/usr/bin/env python3
"""Bind complete recursor rules-field hydration to original member dispatch and physical publication."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList AguaLFrontKeyOracle
 ScanTypes ScanCursorResult ScanCursorRuleList AguaLFrontInductiveSlotCode AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveWorkCode AguaLFrontInductiveRuleVector AguaLFrontInductiveRuleVectorFrame AguaLFrontInductiveRecordOwnership AguaLFrontInductiveRecordPair
 AguaCheckerSourceProgram AguaCheckerFrontInductiveMemberNested AguaCheckerFrontInductiveRuleListHydration.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList AguaLFrontKeyOracle
 ScanTypes ScanCursorResult AguaLFrontInductiveSlotCode AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveWorkCode AguaLFrontInductiveRuleVector AguaLFrontInductiveRuleVectorFrame AguaLFrontInductiveRecordOwnership AguaLFrontInductiveRecordPair.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_rec_rules_slot:
 indSlotValues(W 2)(W(Z.of_nat(keyCode kRules)))=[W 7;W 9;W 3].
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_rec_rules_hydration fuel s base position start returned final records ending:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->WorkReady(heap s)71->
 ScanCursorRuleList.scanRules(frontInput(heap s))start=Success records ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_member"
 [W 2;base;position;W(Z.of_nat(keyCode kRules));W(Z.of_nat start)]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\exists vector,
 RuleVector(heap final)vector records/\
 readWord(heap final)(tier0 70)(add base(W 9))=vector/\
 readWord(heap final)(tier0 70)(add base(W 10))=W(Z.of_nat(List.length records))/\
 WorkReady(heap final)71/\WorkPrefix(heap s)(heap final)71(readWord(heap s)(tier0 71)(W 0))/\
 U(readWord(heap final)(tier0 71)(W 0))=U(readWord(heap s)(tier0 71)(W 0))+3*Z.of_nat(List.length records).
Proof.
 intros Size Ready Parsed Run.
 destruct(checker_inductive_member_nested_result fuel s(W 2)base position(W(Z.of_nat(keyCode kRules)))
 (W(Z.of_nat start))(W 9)(W 3)returned final checker_inductive_rec_rules_slot Run)
 as[Progress[Locals[remaining[vector[count[endpoint[objects[after[Fuel[Child[Returned[CountBound[ObjectBound[Heap[Pointer[CountRead Frame]]]]]]]]]]]]]]]].
 destruct(checker_inductive_rule_list_complete(Datatypes.S remaining)s start[vector;count;endpoint]after records ending Size Ready Parsed Child)
 as[sourceBase[Values[Base[Vector[AfterReady[AfterFrame[Prefix Header]]]]]]].
 injection Values as VectorEqual CountEqual EndpointEqual.
 rewrite <-VectorEqual in Vector;rewrite CountEqual in CountRead;rewrite EndpointEqual in Returned.
 change(indFieldArray(W 2))with(tier0 70)in Pointer,CountRead.
 change(add(W 9)(W 1))with(W 10)in CountRead.
 assert(Other:~In 71%nat[70%nat])by(cbn;intuition discriminate).
 split;[exact Returned|split;[exact Locals|exists vector]].
 split;[eapply rule_vector_frame;[exact Frame|exact Other|exact Vector]|split;[exact Pointer|split;[exact CountRead|split]]].
 - eapply work_ready_frame;[exact Frame|exact Other|exact AfterReady].
 - split.
   + intros index Bound;rewrite(work_read_frame _ _ _ 71 index Frame Other);apply Prefix;exact Bound.
   + rewrite(work_read_frame _ _ _ 71(W 0)Frame Other);exact Header.
Qed.
Theorem checker_inductive_rec_rules_owned fuel s base position start returned final records ending:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->WorkReady(heap s)71->RecordOwned(heap s)base(W 11)->
 ScanCursorRuleList.scanRules(frontInput(heap s))start=Success records ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_member"
 [W 2;base;position;W(Z.of_nat(keyCode kRules));W(Z.of_nat start)]s=Ok(returned,final)->
 RecordOwned(heap final)base(W 11)/\readWord(heap final)(tier0 70)(W 0)=readWord(heap s)(tier0 70)(W 0)/\
 (forall index,U index<U base\/U base+11<=U index->readWord(heap final)(tier0 70)index=readWord(heap s)(tier0 70)index).
Proof.
 intros Size Ready Owned Parsed Run.
 destruct(checker_inductive_member_nested_result fuel s(W 2)base position(W(Z.of_nat(keyCode kRules)))
 (W(Z.of_nat start))(W 9)(W 3)returned final checker_inductive_rec_rules_slot Run)
 as[Progress[Locals[remaining[vector[count[endpoint[objects[after[Fuel[Child[Returned[CountBound[ObjectBound[Heap[Pointer[CountRead Frame]]]]]]]]]]]]]]]].
 destruct(checker_inductive_rule_list_complete(Datatypes.S remaining)s start[vector;count;endpoint]after records ending Size Ready Parsed Child)
 as[sourceBase[Values[Base[Vector[AfterReady[AfterFrame[Prefix Header]]]]]]].
 assert(Other:~In 70%nat[71%nat])by(cbn;intuition discriminate).
 assert(AfterOwned:RecordOwned(heap after)base(W 11)).
 { eapply record_owned_frame;[exact AfterFrame|exact Other|exact Owned]. }
 assert(Preserved:RecordPreserved(heap after)(heap final)base(W 11)).
 { rewrite Heap;apply record_pair_preserved;[change(2<>3);discriminate|exact AfterOwned|change(9+2<=11);lia]. }
 destruct Preserved as[FinalOwned FinalHeader FinalFrame Outside];split;[exact FinalOwned|split].
 - rewrite FinalHeader;exact(work_read_frame _ _ _ 70(W 0)AfterFrame Other).
 - intros index Bound;rewrite Outside;[exact(work_read_frame _ _ _ 70 index AfterFrame Other)|exact Bound].
Qed.
Print Assumptions checker_inductive_rec_rules_owned.
Print Assumptions checker_inductive_rec_rules_hydration.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontInductiveRecRules.v').write_text(TEXT)
    print('Generated original recursor rules-field pointer/count publication with complete typed child metadata.')

if __name__=='__main__':main()
