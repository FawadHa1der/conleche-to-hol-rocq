#!/usr/bin/env python3
"""Bind the exact original expression walk prefix and suffix to the visited memo semantics."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program,Encoder
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 data,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='hoist_walk')
 tail=functions[index][3]
 for _ in range(4):
  if not isinstance(tail,list)or tail[0]!='seq':raise ValueError('walk prefix shape changed')
  tail=tail[2]
 text=f'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLFrontTableOverwrite
 AguaLArenaExprMeaningExtension AguaLHoistMemoRelation AguaLHoistFrame AguaLHoistSeenMeaning AguaLHoistWalkPrefix
 AguaCheckerHoistMemoFind AguaCheckerHoistMemoPut AguaCheckerHoistSeenFrame AguaCheckerSourceProgram AguaCheckerSourceData AguaCheckerSourcePart{index//32:03d}.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLFrontTableOverwrite
 AguaLArenaExprMeaningExtension AguaLHoistMemoRelation AguaLHoistFrame AguaLHoistSeenMeaning AguaLHoistWalkPrefix.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Definition checkerHoistWalkTail:={Encoder('AguaCheckerSource',data).stmt(tail)}.
Theorem checker_hoist_walk_definition:AguaCheckerSourceFn{index:04d}=exactHoistWalk "hs_find" "hs_put" checkerHoistWalkTail.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_hoist_walk_lookup:lookup AguaCheckerSourceProgram "hoist_walk"=Some(exactHoistWalk "hs_find" "hs_put" checkerHoistWalkTail).
Proof. rewrite <-checker_hoist_walk_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W checkerHoistWalkTail.
'''
 text+=r'''Theorem checker_hoist_walk_prefix names levels lists graph expression fuel s key index current target stack count limit table nameTable seen values final:
 FrontExprMeaning names levels lists graph key expression->HoistSparseRelation(MemoSchema 75(W 73))(heap s)table->SeenMeaning table seen->
 HoistSparseRelation(MemoSchema 76(W 75))(heap s)nameTable->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_walk"[key;index;current;target;stack;count;limit]s=Ok(values,final)->
 limit<>W 0/\
 ((seenMember key seen=true/\values=[count]/\final=s)\/
 (seenMember key seen=false/\exists next signal last,
 HoistSparseRelation(MemoSchema 75(W 73))(heap next)(bindFront table key(W 1))/\SeenMeaning(bindFront table key(W 1))(key::seen)/\
 HoistSparseRelation(MemoSchema 76(W 75))(heap next)nameTable/\HoistFrame(heap s)(heap next)/\
 (forall i,(i<7)%nat->locals next i=localsInit[key;index;current;target;stack;count;limit]i)/\
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Nat.pred fuel))checkerHoistWalkTail next=Ok(signal,last)/\
 values=retVal signal/\final=State(heap last)(locals s))).
Proof.
 intros Expression Relation Meaning NameRelation Run.
 destruct(AguaLHoistWalkPrefix.execution AguaCheckerSourceProgram fuel "hoist_walk"(MemoSchema 75(W 73))"hs_find" "hs_put" checkerHoistWalkTail
 s key index current target stack count limit values final table checker_hoist_walk_lookup checker_hs_find_lookup checker_hs_put_lookup
 ltac:(cbn[memoArray];lia)ltac:(vm_compute;intuition discriminate)ltac:(discriminate)Relation(expr_allowed names levels lists graph key expression Expression)Run)
 as[Limit Cases];split;[exact Limit|];destruct Cases as[Hit|Fresh].
 - destruct Hit as[value[Found[Values Final]]];left;exact(conj(AguaLHoistSeenMeaning.present table seen key value Meaning Found)(conj Values Final)).
 - destruct Fresh as[Missing[next[signal[last[Result[Frame[Locals[Tail[Values[Final[args[start[inserted[Heap[Put Next]]]]]]]]]]]]]]].
   right;split;[exact(AguaLHoistSeenMeaning.missing table seen key Meaning Missing)|exists next,signal,last].
   assert(NameStart:HoistSparseRelation(MemoSchema 76(W 75))(heap start)nameTable)by(rewrite Heap;exact NameRelation).
   pose proof(checker_hoist_seen_name_memo "hs_put"(Nat.pred fuel)args start[W 0]inserted nameTable checker_hoist_seen_hs_put_member NameStart Put)as NameAfter.
   assert(NameNext:HoistSparseRelation(MemoSchema 76(W 75))(heap next)nameTable)by(rewrite Next;exact NameAfter).
   exact(conj Result(conj(AguaLHoistSeenMeaning.add table seen key Meaning)(conj NameNext(conj Frame(conj Locals(conj Tail(conj Values Final))))))).
Qed.
Print Assumptions checker_hoist_walk_prefix.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistWalkPrefix.v').write_text(text)
 print('Generated original expression walk prefix with actual seen insertion and exact remaining body.')
if __name__=='__main__':main()
