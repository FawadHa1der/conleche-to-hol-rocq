#!/usr/bin/env python3
"""Check the pinned string-name interning protocol."""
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
    i = next(i for i, f in enumerate(functions) if f[0] == 'intern_nstr')
    text = fr'''(** Exact original string-name intern: unconditional persistent lookup. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaNameGraph AguaLArenaNameGraphExtension AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameDenotationProof AguaLArenaNameSyntax AguaLArenaNamePoolBytes AguaLArenaNameStringRelation AguaLArenaStringInternCode AguaLArenaStringSemanticPost AguaLArenaStringInternInvoke AguaLArenaStringInternSyntax
  AguaCheckerStringRead AguaCheckerStringFind AguaCheckerStringPush AguaCheckerSourceProgram AguaCheckerSourcePart{i//32:03d}.
Import ListNotations Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaNameGraph AguaLArenaNameGraphExtension AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameDenotationProof AguaLArenaNameSyntax AguaLArenaNamePoolBytes AguaLArenaNameStringRelation AguaLArenaStringInternCode AguaLArenaStringSemanticPost AguaLArenaStringInternInvoke AguaLArenaStringInternSyntax.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_intern_nstr_definition : AguaCheckerSourceFn{i:04d}=(exactStringIntern "lit_hash" "nstr_find" "nstr_push" (W 67108864) (W 2214592512)).
Proof. vm_compute; reflexivity. Qed.
Theorem checker_intern_nstr_lookup : lookup AguaCheckerSourceProgram "intern_nstr"=Some (exactStringIntern "lit_hash" "nstr_find" "nstr_push" (W 67108864) (W 2214592512)).
Proof. rewrite <-checker_intern_nstr_definition; vm_compute; reflexivity. Qed.
Print Assumptions checker_intern_nstr_lookup.
Local Opaque AguaCheckerSourceProgram.
Theorem checker_intern_nstr_semantic graph parent fuel state pre o l on values final :
  NameObserved graph (heap state) -> NameDenotes graph pre parent ->
  NameStringStore (heap state) on (strRows (persistentNames graph)) (strRows (scratchNames graph)) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "intern_nstr" [pre;o;l] state=Ok (values,final) ->
  locals final=locals state /\ exists value,values=[value] /\ StringPost graph parent (namePoolBytes (heap state) o l) value (heap final).
Proof.
  intros Obs Parent Store Run; eapply string_intern_invoke;
    [exact Obs|exact Parent|split; reflexivity|exact Store|exact checker_lit_hash_lookup|exact checker_limbs_eq_lookup|exact checker_nstr_match_lookup|exact checker_nstr_find_lookup|
     exact checker_nstr_push_lookup|exact checker_intern_nstr_lookup|exact Run].
Qed.
Theorem checker_intern_nstr_syntax graph parent fuel state pre o l on values final :
  NameObserved graph (heap state) -> NameDenotes graph pre (syntaxToName parent) ->
  NameStringStore (heap state) on (strRows (persistentNames graph)) (strRows (scratchNames graph)) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "intern_nstr" [pre;o;l] state=Ok (values,final) ->
  locals final=locals state /\ exists value graph',values=[value] /\ NameViewsExtend graph graph' /\
    NameObserved graph' (heap final) /\
    NameStringStore (heap final) (nameScratchOpen graph') (strRows (persistentNames graph')) (strRows (scratchNames graph')) /\
    denoteSyntaxName graph' (Datatypes.S (nameDepth (syntaxToName parent))) value=Some (Syntax.NStr parent (namePoolBytes (heap state) o l)).
Proof.
  intros Obs Parent Store Run; eapply string_intern_syntax;
    [exact Obs|exact Parent|split; reflexivity|exact Store|exact checker_lit_hash_lookup|exact checker_limbs_eq_lookup|exact checker_nstr_match_lookup|exact checker_nstr_find_lookup|
     exact checker_nstr_push_lookup|exact checker_intern_nstr_lookup|exact Run].
Qed.
Print Assumptions checker_intern_nstr_semantic.
Print Assumptions checker_intern_nstr_syntax.
''' 
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerStringIntern.v').write_text(text)
    print('Generated exact string-name interning theorem.')


if __name__ == '__main__':
    main()
