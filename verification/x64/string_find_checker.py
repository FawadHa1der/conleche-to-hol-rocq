#!/usr/bin/env python3
"""Check the exact pinned string-name fingerprint finder against its source template."""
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
    i = next(i for i, f in enumerate(functions) if f[0] == 'nstr_find')
    text = fr'''(** Exact literal nstr_find executes full raw component comparison after its fingerprint test. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation AguaLArenaStringFindLogical AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameGraph AguaLArenaNameDenotation AguaLArenaNameDenotationProof AguaLArenaNameSyntax AguaLArenaNameStringRelation AguaLArenaStringFindCode AguaLArenaStringFindReady AguaLArenaStringFindInvoke AguaLArenaStringFindLogical AguaLArenaStringFindDenotation
  AguaCheckerStringRead AguaCheckerSourceProgram AguaCheckerSourcePart{i//32:03d}.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation AguaLArenaStringFindLogical AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameGraph AguaLArenaNameDenotation AguaLArenaNameDenotationProof AguaLArenaNameSyntax AguaLArenaNameStringRelation AguaLArenaStringFindCode AguaLArenaStringFindReady AguaLArenaStringFindInvoke AguaLArenaStringFindLogical AguaLArenaStringFindDenotation.
Unset Implicit Arguments.
Open Scope string_scope.
Open Scope Z_scope.
Theorem checker_nstr_find_definition : AguaCheckerSourceFn{i:04d}=exactStringFind "nstr_match".
Proof. vm_compute; reflexivity. Qed.
Theorem checker_nstr_find_lookup : lookup AguaCheckerSourceProgram "nstr_find"=Some (exactStringFind "nstr_match").
Proof. rewrite <-checker_nstr_find_definition; vm_compute; reflexivity. Qed.
Print Assumptions checker_nstr_find_lookup.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_nstr_find_execution fuel state tier pre o l hash values final :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "nstr_find" [tier;pre;o;l;hash] state=Ok (values,final) ->
  values=stringFindProbe (heap state) tier pre o l hash /\ final=state /\ values<>[].
Proof. apply string_find_invoke with (matchName:="nstr_match") (eqName:="limbs_eq"); [exact checker_limbs_eq_lookup|exact checker_nstr_match_lookup|exact checker_nstr_find_lookup]. Qed.
Theorem checker_nstr_find_logical fuel state tier tb pre o l values final :
  NameStringTier (heap state) tier tb -> TierLayout (constructorSchema CStr) (heap state) tier ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "nstr_find" [tier;pre;o;l;nameStringHash pre (namePoolBytes (heap state) o l)] state=Ok (values,final) ->
  final=state /\ StringFindResult tier tb (pre,namePoolBytes (heap state) o l) values.
Proof. apply string_find_correct with (matchName:="nstr_match") (eqName:="limbs_eq"); [exact checker_limbs_eq_lookup|exact checker_nstr_match_lookup|exact checker_nstr_find_lookup]. Qed.
Theorem checker_nstr_find_syntax graph fuel state tier pre o l parent i j d final : U tier<2 ->
  NameStringTier (heap state) tier (strRows (nameRowsAt graph (U tier))) ->
  TierLayout (constructorSchema CStr) (heap state) tier ->
  ((U tier =? 0) || nameScratchOpen graph)=true -> NameDenotes graph pre (syntaxToName parent) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "nstr_find" [tier;pre;o;l;nameStringHash pre (namePoolBytes (heap state) o l)] state=Ok ([W 1;i;j;d],final) ->
  final=state /\ denoteSyntaxName graph (Datatypes.S (nameDepth (syntaxToName parent)))
    (makeHandle (constructorSchema CStr) tier i)=Some (Syntax.NStr parent (namePoolBytes (heap state) o l)).
Proof.
  intros Tier Rel Layout Open Parent Run.
  destruct (string_find_denotes graph AguaCheckerSourceProgram "nstr_find" "nstr_match" "limbs_eq" fuel state tier pre o l
    (syntaxToName parent) i j d final Tier checker_limbs_eq_lookup checker_nstr_match_lookup checker_nstr_find_lookup Rel Layout Open Parent Run) as [State D].
  split; [exact State|]; apply syntax_name_complete; [exact D|apply Nat.le_refl].
Qed.
Print Assumptions checker_nstr_find_logical.
Print Assumptions checker_nstr_find_syntax.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerStringFind.v').write_text(text)
    print('Generated exact string-name finder equation.')


if __name__ == '__main__':
    main()
