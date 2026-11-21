#!/usr/bin/env python3
"""Bind actual nested recursor rules execution to full metadata and two-arena preservation invariants."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList AguaLFrontKeyOracle
 ScanTypes Scan ScanCursorResult ScanCursorRuleList AguaLFrontInductiveFieldPutCode AguaLFrontInductiveFieldStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveRuleVectorFrame AguaLFrontInductiveRecordOwnership AguaLFrontInductiveRecordPair AguaLFrontInductiveRecordPairOther
 AguaLFrontInductiveRecStored AguaLFrontInductiveRecSeenRules AguaLFrontInductiveRecEnvironment
 AguaCheckerSourceProgram AguaCheckerFrontInductiveMemberNested AguaCheckerFrontInductiveRuleListHydration AguaCheckerFrontInductiveRecRules.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList AguaLFrontKeyOracle
 ScanTypes ScanCursorResult AguaLFrontInductiveFieldPutCode AguaLFrontInductiveFieldStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveRuleVectorFrame AguaLFrontInductiveRecordOwnership AguaLFrontInductiveRecordPair AguaLFrontInductiveRecordPairOther
 AguaLFrontInductiveRecStored AguaLFrontInductiveRecSeenRules AguaLFrontInductiveRecEnvironment.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_rec_rules_seen fuel s base position start seen record values ending returned final:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->WorkReady(heap s)71->RecordOwned(heap s)base(W 11)->RecSeen(heap s)base seen record->
 ScanCursorRuleList.scanRules(frontInput(heap s))start=Success values ending->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_member"
 [W 2;base;position;W(Z.of_nat(keyCode kRules));W(Z.of_nat start)]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\RecPreserved(heap s)(heap final)base/\
 RecSeen(heap final)base(Nat.lor seen 512)(Scan.set_recRules values record).
Proof.
 intros Size Ready Owned Seen Parsed Run.
 destruct(checker_inductive_member_nested_result fuel s(W 2)base position(W(Z.of_nat(keyCode kRules)))
 (W(Z.of_nat start))(W 9)(W 3)returned final checker_inductive_rec_rules_slot Run)
 as[Progress[Locals[remaining[vector[count[endpoint[objects[after[Fuel[Child[Returned[CountBound[ObjectBound[Heap[Pointer[CountRead Frame]]]]]]]]]]]]]]]].
 destruct(checker_inductive_rule_list_complete(Datatypes.S remaining)s start[vector;count;endpoint]after values ending Size Ready Parsed Child)
 as[sourceBase[Values[Base[Vector[AfterReady[AfterFrame[Prefix Header]]]]]]].
 injection Values as VectorEqual CountEqual EndpointEqual.
 rewrite <-VectorEqual in Vector;rewrite CountEqual in CountRead;rewrite EndpointEqual in Returned.
 change(indFieldArray(W 2))with(tier0 70)in Pointer,CountRead;change(add(W 9)(W 1))with(W 10)in CountRead.
 assert(RecordOther:~In 70%nat[71%nat])by(cbn;intuition discriminate).
 assert(ListOther:~In 71%nat[70%nat])by(cbn;intuition discriminate).
 assert(AfterOwned:RecordOwned(heap after)base(W 11)).
 { eapply record_owned_frame;[exact AfterFrame|exact RecordOther|exact Owned]. }
 assert(Preserved:RecordPreserved(heap after)(heap final)base(W 11)).
 { rewrite Heap;apply record_pair_preserved;[change(2<>3);discriminate|exact AfterOwned|change(9+2<=11);lia]. }
 assert(FullFrame:WordStoreFrame[70;71]%nat(heap s)(heap final)).
 { eapply word_store_trans;[eapply word_store_widen;[|exact AfterFrame]|eapply word_store_widen;[|exact Frame]];cbn;intuition. }
 assert(FinalVector:AguaLFrontInductiveRuleVector.AguaLFrontInductiveRuleVector.RuleVector(heap final)vector values).
 { eapply rule_vector_frame;[exact Frame|exact ListOther|exact Vector]. }
 assert(OtherFields:forall other,U other<9->readWord(heap final)(tier0 70)(add base other)=readWord(heap s)(tier0 70)(add base other)).
 { intros other Bound;rewrite Heap;rewrite(record_pair_other(heap after)(W 2)base(W 11)(W 9)vector count other).
   - exact(work_read_frame _ _ _ 70(add base other)AfterFrame RecordOther).
   - change(2<>3);discriminate.
   - exact AfterOwned.
   - change(9+2<=11);lia.
   - change(U other<11);lia.
   - intro Equal;apply(f_equal U)in Equal;change(9=U other)in Equal;lia.
   - intro Equal;apply(f_equal U)in Equal;change(10=U other)in Equal;lia. }
 split;[exact Returned|split;[exact Locals|split]].
 - destruct Preserved as[FinalOwned FinalHeader FinalFrame Outside];constructor.
   + exact FinalOwned.
   + rewrite FinalHeader;exact(work_read_frame _ _ _ 70(W 0)AfterFrame RecordOther).
   + intros index Bound;rewrite Outside;[exact(work_read_frame _ _ _ 70 index AfterFrame RecordOther)|exact Bound].
   + eapply work_ready_frame;[exact Frame|exact ListOther|exact AfterReady].
   + rewrite(work_read_frame _ _ _ 71(W 0)Frame ListOther),Header;lia.
   + intros index Bound;rewrite(work_read_frame _ _ _ 71 index Frame ListOther);apply Prefix;exact Bound.
   + exact FullFrame.
 - eapply rec_seen_rules;[exact Seen|exact FullFrame|exact Pointer|exact CountRead|exact FinalVector|exact OtherFields].
Qed.
Print Assumptions checker_inductive_rec_rules_seen.
'''

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontInductiveRecRulesSeen.v').write_text(TEXT)
    print('Generated original nested rules member full RecSeen update and compositional recursor environment preservation.')

if __name__=='__main__':main()
