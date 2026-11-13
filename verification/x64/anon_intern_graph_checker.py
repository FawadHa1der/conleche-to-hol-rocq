#!/usr/bin/env python3
"""Bind the complete literal anonymous-name intern function to exact graph/Syntax semantics."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source changed')
    text = '(** Complete literal intern_nanon produces exactly Syntax.NAnon and retains\n    its physically observed name graph and complete aligned nullary store. *)\nFrom Stdlib Require Import Lists.List Strings.String ZArith.ZArith.\nFrom ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaNullaryAppend AguaLArenaNameGraph AguaLArenaNameGraphExtension AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameSyntax AguaLArenaAnonSemanticPost AguaLArenaAnonInternInvoke AguaLArenaAnonInternSyntax AguaCheckerSourceProgram AguaCheckerNullaryFind AguaCheckerNullaryPush AguaCheckerNullaryIntern.\nImport ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaNullaryAppend AguaLArenaNameGraph AguaLArenaNameGraphExtension AguaLArenaNamePhysical AguaLArenaNameDenotation AguaLArenaNameSyntax AguaLArenaAnonSemanticPost AguaLArenaAnonInternInvoke AguaLArenaAnonInternSyntax.\nOpen Scope string_scope.\nUnset Implicit Arguments.\nLocal Opaque AguaCheckerSourceProgram.\nTheorem checker_intern_nanon_semantic graph fuel state on values final :\n  NameObserved graph (heap state) ->\n  NullaryStore unit word NameKind (constructorSchema CAnon) (heap state) on\n    (anonRows (persistentNames graph)) (anonRows (scratchNames graph)) ->\n  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "intern_nanon" [] state=Ok (values,final) ->\n  locals final=locals state /\\ exists value,values=[value] /\\ AnonPost graph value (heap final).\nProof.\n  intros Obs Store Run.\n  exact (anon_intern_invoke graph AguaCheckerSourceProgram fuel "intern_nanon" "nanon_find" "nanon_push"\n    checker_nanon_push_growth state on values final Obs Store\n    checker_nanon_find_lookup checker_nanon_push_lookup checker_intern_nanon_lookup Run).\nQed.\nPrint Assumptions checker_intern_nanon_semantic.\nTheorem checker_intern_nanon_syntax graph fuel state on values final :\n  NameObserved graph (heap state) ->\n  NullaryStore unit word NameKind (constructorSchema CAnon) (heap state) on\n    (anonRows (persistentNames graph)) (anonRows (scratchNames graph)) ->\n  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel) "intern_nanon" [] state=Ok (values,final) ->\n  locals final=locals state /\\ exists value graph\',values=[value] /\\ NameViewsExtend graph graph\' /\\\n    NameObserved graph\' (heap final) /\\\n    NullaryStore unit word NameKind (constructorSchema CAnon) (heap final) (nameScratchOpen graph\')\n      (anonRows (persistentNames graph\')) (anonRows (scratchNames graph\')) /\\\n    denoteSyntaxName graph\' 1 value=Some Syntax.NAnon.\nProof.\n  intros Obs Store Run.\n  exact (anon_intern_syntax graph AguaCheckerSourceProgram fuel "intern_nanon" "nanon_find" "nanon_push"\n    checker_nanon_push_growth state on values final Obs Store\n    checker_nanon_find_lookup checker_nanon_push_lookup checker_intern_nanon_lookup Run).\nQed.\nPrint Assumptions checker_intern_nanon_syntax.\n'
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerAnonInternGraph.v').write_text(text)
    print('Generated complete literal anonymous-name intern graph and exact Syntax denotation.')


if __name__ == '__main__':
    main()
