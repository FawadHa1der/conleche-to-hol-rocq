#!/usr/bin/env python3
"""Check the pinned numeric-name interning protocol."""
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
    i = next(i for i, f in enumerate(functions) if f[0] == 'intern_nnum')
    text = fr'''(** Exact original numeric-name intern: unconditional persistent lookup. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaNameGraph AguaLArenaNameGraphExtension AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameDenotationProof AguaLArenaNameSyntax AguaLArenaNameNumberRelation AguaLArenaNumberInternCode AguaLArenaNumberSemanticPost AguaLArenaNumberInternInvoke AguaLArenaNumberInternSyntax
  AguaCheckerNumberFind AguaCheckerNumberPush AguaCheckerSourceProgram AguaCheckerSourcePart{i//32:03d}.
Import ListNotations Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaNameGraph AguaLArenaNameGraphExtension AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameDenotationProof AguaLArenaNameSyntax AguaLArenaNameNumberRelation AguaLArenaNumberInternCode AguaLArenaNumberSemanticPost AguaLArenaNumberInternInvoke AguaLArenaNumberInternSyntax.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_intern_nnum_definition : AguaCheckerSourceFn{i:04d}=(exactNumberIntern "nnum_find" "nnum_push" (W 134217728) (W 2281701376)).
Proof. vm_compute; reflexivity. Qed.
Theorem checker_intern_nnum_lookup : lookup AguaCheckerSourceProgram "intern_nnum"=Some (exactNumberIntern "nnum_find" "nnum_push" (W 134217728) (W 2281701376)).
Proof. rewrite <-checker_intern_nnum_definition; vm_compute; reflexivity. Qed.
Print Assumptions checker_intern_nnum_lookup.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_intern_nnum_semantic graph parent fuel state pre num on values final :
  NameObserved graph (heap state) -> NameDenotes graph pre parent ->
  NameNumberStore (heap state) on (numRows (persistentNames graph)) (numRows (scratchNames graph)) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "intern_nnum" [pre;num] state=Ok (values,final) ->
  locals final=locals state /\ exists value,values=[value] /\ NumberPost graph parent num value (heap final).
Proof.
  intros Obs Parent Store Run; eapply number_intern_invoke;
    [exact Obs|exact Parent|split; reflexivity|exact Store|exact checker_nnum_find_lookup|
     exact checker_nnum_push_lookup|exact checker_intern_nnum_lookup|exact Run].
Qed.
Theorem checker_intern_nnum_syntax graph parent fuel state pre num on values final :
  NameObserved graph (heap state) -> NameDenotes graph pre (syntaxToName parent) ->
  NameNumberStore (heap state) on (numRows (persistentNames graph)) (numRows (scratchNames graph)) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "intern_nnum" [pre;num] state=Ok (values,final) ->
  locals final=locals state /\ exists value graph',values=[value] /\ NameViewsExtend graph graph' /\
    NameObserved graph' (heap final) /\
    NameNumberStore (heap final) (nameScratchOpen graph') (numRows (persistentNames graph')) (numRows (scratchNames graph')) /\
    denoteSyntaxName graph' (Datatypes.S (nameDepth (syntaxToName parent))) value=Some (Syntax.NNum parent (Z.to_nat (U num))).
Proof.
  intros Obs Parent Store Run; eapply number_intern_syntax;
    [exact Obs|exact Parent|split; reflexivity|exact Store|exact checker_nnum_find_lookup|
     exact checker_nnum_push_lookup|exact checker_intern_nnum_lookup|exact Run].
Qed.
Print Assumptions checker_intern_nnum_semantic.
Print Assumptions checker_intern_nnum_syntax.
''' 
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerNumberIntern.v').write_text(text)
    print('Generated exact numeric-name interning theorem.')


if __name__ == '__main__':
    main()
