#!/usr/bin/env python3
"""Check the actual name-index closure retains the separate seen memo and pins."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
from front_parameter_frame_checker import children

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);bodies={n:b for n,_,_,b in functions};selected={'hn_clear','hoist_index_go'};pending=list(selected)
 while pending:
  for n in children(bodies[pending.pop()]):
   if n not in selected:selected.add(n);pending.append(n)
 names=';'.join('"'+n+'"'for n in sorted(selected))
 text=f'''From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRelation
 AguaLArenaProtectedMemos AguaLArenaMemoFrameRelation AguaLHoistMemoRelation AguaLHoistFrame
 AguaLProtectedArray AguaLProtectedControlCell AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRelation
 AguaLArenaProtectedMemos AguaLArenaMemoFrameRelation AguaLHoistMemoRelation AguaLHoistFrame AguaLProtectedArray.
Open Scope string_scope.
Unset Implicit Arguments.
Definition checkerHoistNameIndexNames:=[{names}].
Definition checkerHoistNameIndexCalls name:=existsb(String.eqb name)checkerHoistNameIndexNames.
Theorem checker_hoist_name_index_seen_safe:arrayProgramSafeb 75 checkerHoistNameIndexCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_hoist_name_index_pins_safe:arrayProgramSafeb 128 checkerHoistNameIndexCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_hoist_name_index_stamp_safe:AguaLProtectedControlCell.controlProgramSafeb(W 73)checkerHoistNameIndexCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_name_index_seen_frame name fuel args s values final:
 In name checkerHoistNameIndexNames->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name args s=Ok(values,final)->
 words(heap final)(tier0 75)=words(heap s)(tier0 75)/\\
 words(heap final)(tier0 128)=words(heap s)(tier0 128)/\\
 readWord(heap final)(tier0 1)(W 73)=readWord(heap s)(tier0 1)(W 73).
Proof.
 intros Member Call;assert(Allowed:checkerHoistNameIndexCalls name=true).
 {{ unfold checkerHoistNameIndexCalls;apply existsb_exists;exists name;split;[exact Member|apply String.eqb_refl]. }}
 split.
 - exact(call_array_preserved 75 checkerHoistNameIndexCalls AguaCheckerSourceProgram fuel name args s values final
    (array_program_closed 75 checkerHoistNameIndexCalls AguaCheckerSourceProgram checker_hoist_name_index_seen_safe)Allowed Call(tier0 75)eq_refl).
 - split.
   + exact(call_array_preserved 128 checkerHoistNameIndexCalls AguaCheckerSourceProgram fuel name args s values final
      (array_program_closed 128 checkerHoistNameIndexCalls AguaCheckerSourceProgram checker_hoist_name_index_pins_safe)Allowed Call(tier0 128)eq_refl).
   + exact(AguaLProtectedControlCell.call_control_preserved(W 73)checkerHoistNameIndexCalls AguaCheckerSourceProgram fuel name args s values final
      (AguaLProtectedControlCell.control_program_closed(W 73)checkerHoistNameIndexCalls AguaCheckerSourceProgram checker_hoist_name_index_stamp_safe)Allowed Call).
Qed.
Theorem checker_hoist_name_index_seen name fuel args s values final table:
 In name checkerHoistNameIndexNames->HoistFrame(heap s)(heap final)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name args s=Ok(values,final)->
 HoistSparseRelation(MemoSchema 75(W 73))(heap s)table->HoistSparseRelation(MemoSchema 75(W 73))(heap final)table.
Proof.
 intros Member Frame Call Relation;destruct(checker_hoist_name_index_seen_frame name fuel args s values final Member Call)as[Seen[Pins Stamp]].
 eapply(memo_frame_relation word word(MemoSchema 75(W 73))hoistWordCodec HoistWordValue(heap s)(heap final)table).
 - split;[exact Seen|split;[exact Stamp|apply(hoist_frame_sizes _ _ Frame)]].
 - intros stored value Meaning;exact Meaning.
 - exact Relation.
Qed.
'''
 for name in ['hn_clear','hoist_index_go']:
  text+=f'''Theorem checker_hoist_name_index_{name}_member:In "{name}" checkerHoistNameIndexNames.
Proof. vm_compute;tauto. Qed.
'''
 text+='Print Assumptions checker_hoist_name_index_seen.\n'
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistIndexSeenFrame.v').write_text(text)
 print('Generated exact name-index closure preserving seen memo/pins;',len(selected),'functions; no compiler invoked.')
if __name__=='__main__':main()
