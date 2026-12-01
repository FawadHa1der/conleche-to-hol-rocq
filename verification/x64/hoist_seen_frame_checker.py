#!/usr/bin/env python3
"""Check exact expression-walk/seen-memo closure preserves the constructed name index."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
from front_parameter_frame_checker import children

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source);bodies={n:b for n,_,_,b in functions};selected={'hoist_walk','hoist_rules_go','hoist_block_go','hoist_deps_of','hs_clear','hs_find','hs_put'};pending=list(selected)
 while pending:
  for n in children(bodies[pending.pop()]):
   if n not in selected:selected.add(n);pending.append(n)
 names=';'.join('"'+n+'"'for n in sorted(selected))
 text=f'''From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLProtectedArray AguaLProtectedControlCell AguaLBceFacts AguaLBcePostContract AguaLBcePost AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaProtectedMemos AguaLArenaMemoFrameRelation AguaLHoistMemoRelation AguaCheckerSourceProgram AguaCheckerByteFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLProtectedArray AguaLBceFacts AguaLBcePostContract AguaLBcePost AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaProtectedMemos AguaLArenaMemoFrameRelation AguaLHoistMemoRelation.
Open Scope string_scope.
Unset Implicit Arguments.
Definition checkerHoistSeenNames:=[{names}].
Definition checkerHoistSeenCalls name:=existsb(String.eqb name)checkerHoistSeenNames.
Theorem checker_hoist_seen_name_array_safe:arrayProgramSafeb 76 checkerHoistSeenCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_hoist_seen_params_safe:arrayProgramSafeb 68 checkerHoistSeenCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_hoist_seen_rows_safe:arrayProgramSafeb 67 checkerHoistSeenCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_hoist_seen_name_stamp_safe:AguaLProtectedControlCell.controlProgramSafeb(W 75)checkerHoistSeenCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_hoist_seen_frame name fuel args s values final:
 In name checkerHoistSeenNames->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name args s=Ok(values,final)->
 words(heap final)(tier0 76)=words(heap s)(tier0 76)/\\words(heap final)(tier0 68)=words(heap s)(tier0 68)/\\
 words(heap final)(tier0 67)=words(heap s)(tier0 67)/\\
 readWord(heap final)(tier0 1)(W 75)=readWord(heap s)(tier0 1)(W 75)/\\
 (forall a,bytes(heap final)a=bytes(heap s)a).
Proof.
 intros Member Run;assert(Allowed:checkerHoistSeenCalls name=true).
 {{ unfold checkerHoistSeenCalls;apply existsb_exists;exists name;split;[exact Member|apply String.eqb_refl]. }}
 split.
 - exact(call_array_preserved 76 checkerHoistSeenCalls AguaCheckerSourceProgram fuel name args s values final
   (array_program_closed 76 checkerHoistSeenCalls AguaCheckerSourceProgram checker_hoist_seen_name_array_safe)Allowed Run(tier0 76)eq_refl).
 - split.
   + exact(call_array_preserved 68 checkerHoistSeenCalls AguaCheckerSourceProgram fuel name args s values final
     (array_program_closed 68 checkerHoistSeenCalls AguaCheckerSourceProgram checker_hoist_seen_params_safe)Allowed Run(tier0 68)eq_refl).
   + split.
     * exact(call_array_preserved 67 checkerHoistSeenCalls AguaCheckerSourceProgram fuel name args s values final
       (array_program_closed 67 checkerHoistSeenCalls AguaCheckerSourceProgram checker_hoist_seen_rows_safe)Allowed Run(tier0 67)eq_refl).
     * split.
       -- exact(AguaLProtectedControlCell.call_control_preserved(W 75)checkerHoistSeenCalls AguaCheckerSourceProgram fuel name args s values final
         (AguaLProtectedControlCell.control_program_closed(W 75)checkerHoistSeenCalls AguaCheckerSourceProgram checker_hoist_seen_name_stamp_safe)Allowed Run).
       -- intro a;exact(@checker_source_byte_frame fuel name args s values final Run a).
Qed.
'''
 for name in ['hoist_walk','hoist_note','hoist_ix','hoist_app','hoist_lam','hoist_forall','hoist_let','hoist_proj','hoist_fvar','hoist_rules_go','hoist_block_go','hoist_deps_of','hs_clear','hs_find','hs_put']:
  text+=f'''Theorem checker_hoist_seen_{name}_member:In "{name}" checkerHoistSeenNames.
Proof. vm_compute;tauto. Qed.
'''
 text+=r'''Theorem checker_hoist_seen_name_memo name fuel args s values final table:
 In name checkerHoistSeenNames->HoistSparseRelation(MemoSchema 76(W 75))(heap s)table->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name args s=Ok(values,final)->
 HoistSparseRelation(MemoSchema 76(W 75))(heap final)table.
Proof.
 intros Member Relation Run;destruct(checker_hoist_seen_frame name fuel args s values final Member Run)as[Array[Params[Rows[Stamp Bytes]]]].
 eapply(memo_frame_relation word word(MemoSchema 76(W 75))hoistWordCodec HoistWordValue(heap s)).
 - split;[exact Array|split;[exact Stamp|]].
   exact(proj2(proj2(@invoke_sizes AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name args values s final(fsound_exec AguaCheckerSourceProgram fuel)Run))(tier0 1)).
 - intros w v Value;exact Value.
 - exact Relation.
Qed.
Print Assumptions checker_hoist_seen_frame.
Print Assumptions checker_hoist_seen_name_memo.
''' 
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistSeenFrame.v').write_text(text)
 print('Generated exact hoist expression-walk and seen-memo closure frame for',len(selected),'original functions.')
if __name__=='__main__':main()
