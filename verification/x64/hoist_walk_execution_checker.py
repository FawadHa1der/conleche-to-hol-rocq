#!/usr/bin/env python3
"""Compose actual visited-set insertion with complete physical constructor dispatch."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLFrontTableOverwrite
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprMeaningExtension
 AguaLHoistMemoRelation AguaLHoistFrame AguaLHoistSeenMeaning AguaLHoistExprFrame AguaLHoistWalkTailCode
 AguaCheckerHoistWalkPrefix AguaCheckerHoistWalkDispatch AguaCheckerHoistEffects AguaCheckerHoistSeenFrame AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLFrontTableOverwrite
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprMeaningExtension
 AguaLHoistMemoRelation AguaLHoistFrame AguaLHoistSeenMeaning AguaLHoistWalkTailCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_walk_execution names levels lists graph expression node fuel s key index current target stack count limit table nameTable seen values final:
 FrontExprMeaning names levels lists graph key expression->physicalExprView(heap s)key=Some node->
 HoistSparseRelation(MemoSchema 75(W 73))(heap s)table->SeenMeaning table seen->
 HoistSparseRelation(MemoSchema 76(W 75))(heap s)nameTable->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_walk"[key;index;current;target;stack;count;limit]s=Ok(values,final)->
 HoistFrame(heap s)(heap final)/\HoistSparseRelation(MemoSchema 76(W 75))(heap final)nameTable/\limit<>W 0/\
 ((seenMember key seen=true/\values=[count]/\final=s)\/
 (seenMember key seen=false/\exists next signal last,
 HoistSparseRelation(MemoSchema 75(W 73))(heap next)(bindFront table key(W 1))/\SeenMeaning(bindFront table key(W 1))(key::seen)/\
 HoistSparseRelation(MemoSchema 76(W 75))(heap next)nameTable/\HoistFrame(heap s)(heap next)/\
 (forall i,(i<7)%nat->locals next i=localsInit[key;index;current;target;stack;count;limit]i)/\
 branchResult AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Nat.pred fuel))node next signal last/\
 values=retVal signal/\final=State(heap last)(locals s))).
Proof.
 intros Expression View Relation Meaning NameRelation Run.
 split;[exact(proj2(checker_hoist_source_frame "hoist_walk" fuel _ s values final checker_hoist_effects_hoist_walk_member Run))|].
 split;[exact(checker_hoist_seen_name_memo "hoist_walk" fuel _ s values final nameTable checker_hoist_seen_hoist_walk_member NameRelation Run)|].
 destruct(checker_hoist_walk_prefix names levels lists graph expression fuel s key index current target stack count limit table nameTable seen values final
 Expression Relation Meaning NameRelation Run)as[Limit Cases];split;[exact Limit|].
 destruct Cases as[Hit|[Missing[next[signal[last[Memo[Seen[Names[Frame[Locals[Tail[Values Final]]]]]]]]]]]];[left;exact Hit|].
 right;split;[exact Missing|exists next,signal,last].
 assert(ViewNext:physicalExprView(heap next)(locals next 0)=Some node).
 { rewrite(Locals 0%nat ltac:(lia));change(physicalExprView(heap next)key=Some node).
   rewrite(AguaLHoistExprFrame.physical(heap s)(heap next)key Frame);exact View. }
 pose proof(checker_hoist_walk_tail node(Nat.pred fuel)next signal last ViewNext Tail)as Dispatch.
 exact(conj Memo(conj Seen(conj Names(conj Frame(conj Locals(conj Dispatch(conj Values Final))))))).
Qed.
Print Assumptions checker_hoist_walk_execution.
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerHoistWalkExecution.v').write_text(TEXT)
    print('Generated full visited-prefix and physical dispatch composition.')


if __name__ == '__main__':
    main()
