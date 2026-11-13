#!/usr/bin/env python3
"""Check the exact pinned numeric-name fingerprint finder against its source template."""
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
    i = next(i for i, f in enumerate(functions) if f[0] == 'nnum_find')
    text = fr'''(** The exact literal nnum_find uses two full-width record comparisons
    following its slot fingerprint test. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaNameGraph AguaLArenaNameDenotation AguaLArenaNameDenotationProof AguaLArenaNameSyntax AguaLArenaNameNumberRelation AguaLArenaNumberFindCode AguaLArenaNumberFindReady AguaLArenaNumberFindInvoke AguaLArenaNumberFindLogical AguaLArenaNumberFindDenotation
  AguaCheckerSourceProgram AguaCheckerSourcePart{i//32:03d}.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaNameGraph AguaLArenaNameDenotation AguaLArenaNameDenotationProof AguaLArenaNameSyntax AguaLArenaNameNumberRelation AguaLArenaNumberFindCode AguaLArenaNumberFindReady AguaLArenaNumberFindInvoke AguaLArenaNumberFindLogical AguaLArenaNumberFindDenotation.
Unset Implicit Arguments.
Open Scope string_scope.
Open Scope Z_scope.
Theorem checker_nnum_find_definition : AguaCheckerSourceFn{i:04d}=exactNumberFind.
Proof. vm_compute; reflexivity. Qed.
Theorem checker_nnum_find_lookup : lookup AguaCheckerSourceProgram "nnum_find"=Some exactNumberFind.
Proof. rewrite <-checker_nnum_find_definition; vm_compute; reflexivity. Qed.
Print Assumptions checker_nnum_find_lookup.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_nnum_find_execution fuel state tier pre num hash values final :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "nnum_find" [tier;pre;num;hash] state=Ok (values,final) ->
  values=numberFindProbe (heap state) tier pre num hash /\ final=state /\ values<>[].
Proof. apply number_find_invoke; exact checker_nnum_find_lookup. Qed.
Theorem checker_nnum_find_logical fuel state tier tb pre num values final :
  NameNumberTier (heap state) tier tb -> TierLayout (constructorSchema CNum) (heap state) tier ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "nnum_find" [tier;pre;num;fnvPair pre num] state=Ok (values,final) ->
  final=state /\ PairFindResult word NameKind (constructorSchema CNum) tier tb (pre,num) values.
Proof. apply number_find_correct; exact checker_nnum_find_lookup. Qed.
Theorem checker_nnum_find_syntax graph fuel state tier pre num parent i j d final : U tier<2 ->
  NameNumberTier (heap state) tier (numRows (nameRowsAt graph (U tier))) ->
  TierLayout (constructorSchema CNum) (heap state) tier ->
  ((U tier =? 0) || nameScratchOpen graph)=true -> NameDenotes graph pre (syntaxToName parent) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "nnum_find" [tier;pre;num;fnvPair pre num] state=Ok ([W 1;i;j;d],final) ->
  final=state /\ denoteSyntaxName graph (Datatypes.S (nameDepth (syntaxToName parent)))
    (makeHandle (constructorSchema CNum) tier i)=Some (Syntax.NNum parent (Z.to_nat (U num))).
Proof.
  intros Tier Rel Layout Open Parent Run.
  destruct (number_find_denotes graph AguaCheckerSourceProgram "nnum_find" fuel state tier pre num
    (syntaxToName parent) i j d final Tier checker_nnum_find_lookup Rel Layout Open Parent Run) as [State D].
  split; [exact State|]; apply syntax_name_complete; [exact D|apply Nat.le_refl].
Qed.
Print Assumptions checker_nnum_find_logical.
Print Assumptions checker_nnum_find_syntax.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerNumberFind.v').write_text(text)
    print('Generated exact numeric-name finder equation.')


if __name__ == '__main__':
    main()
