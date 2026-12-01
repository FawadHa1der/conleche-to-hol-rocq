#!/usr/bin/env python3
"""Prove the original complete front_reset call clears all source bindings."""
import argparse
import hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source changed')
    _, functions = read_program(source)
    fid = next(i for i, f in enumerate(functions) if f[0] == 'front_reset')
    text = fr'''(** Complete original frontend reset: all old source bindings disappear,
    while allocated graph, declaration and payload words remain physically retained. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLFrontSourceIds
 AguaLFrontResetCode AguaLFrontResetCalls AguaLFrontResetExecution AguaLFrontResetTables
 AguaCheckerSourceProgram AguaCheckerSourcePart{fid // 32:03d} AguaCheckerFrontMemoClear.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLFrontSourceIds
 AguaLFrontResetCode AguaLFrontResetCalls AguaLFrontResetExecution AguaLFrontResetTables.
Open Scope Z_scope.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_front_reset_definition:AguaCheckerSourceFn{fid:04d}=
 exactFrontReset "nid_sp_clear" "lid_sp_clear" "eid_sp_clear".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_front_reset_lookup:lookup AguaCheckerSourceProgram "front_reset"=
 Some(exactFrontReset "nid_sp_clear" "lid_sp_clear" "eid_sp_clear").
Proof. rewrite <-checker_front_reset_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_front_reset_execution fuel s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_reset"[]s=Ok(values,final)->
 values=[W 0]/\locals final=locals s/\heap final=frontResetMemory(heap s)/\
 ResetSparseAccepted(frontResetPrefix(heap s)).
Proof.
 intro Run;destruct(front_reset_invoke AguaCheckerSourceProgram "front_reset" "nid_sp_clear" "lid_sp_clear" "eid_sp_clear"
 fuel s values final checker_front_reset_lookup checker_nid_sp_clear_lookup checker_lid_sp_clear_lookup checker_eid_sp_clear_lookup Run)
 as[Values[Locals[Memory[B70[B71[B72 Accepted]]]]]].
 exact(conj Values(conj Locals(conj Memory Accepted))).
Qed.
Theorem checker_front_reset_empty fuel s values final names levels exprs:
 FrontSourceTable 64(W 70)(MemoSchema 72(W 64))(heap s)names->
 FrontSourceTable 65(W 71)(MemoSchema 73(W 66))(heap s)levels->
 FrontSourceTable 66(W 72)(MemoSchema 74(W 68))(heap s)exprs->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"front_reset"[]s=Ok(values,final)->
 values=[W 0]/\locals final=locals s/\heap final=frontResetMemory(heap s)/\
 FrontSourceTable 64(W 70)(MemoSchema 72(W 64))(heap final)[]/\
 FrontSourceTable 65(W 71)(MemoSchema 73(W 66))(heap final)[]/\
 FrontSourceTable 66(W 72)(MemoSchema 74(W 68))(heap final)[].
Proof.
 intros Names Levels Exprs Run;destruct(checker_front_reset_execution fuel s values final Run)as[Values[Locals[Memory Accepted]]].
 split;[exact Values|split;[exact Locals|split;[exact Memory|]]].
 rewrite Memory;exact(reset_source_tables(heap s)names levels exprs Names Levels Exprs Accepted).
Qed.
Print Assumptions checker_front_reset_execution.
Print Assumptions checker_front_reset_empty.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output/'AguaCheckerFrontReset.v').write_text(text)
    print('Generated the original complete frontend reset with exact empty source tables.')


if __name__ == '__main__':
    main()
