#!/usr/bin/env python3
"""Derive the complete literal call footprint from the original source execution."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFirstCallAccepted AguaLArenaPool AguaLFrontNodeLiteralCode AguaLFrontNodeLiteralAccepted AguaLFrontLiteralCallFrame
 AguaCheckerSourceProgram AguaCheckerFrontLiteralBounds AguaCheckerFrontLiteralIntern AguaCheckerFrontLiteralArena AguaCheckerFrontNodeLiteral AguaCheckerFrontLiteralResources.
Import ListNotations X64Words AguaL AguaLFirstCallAccepted AguaLArenaPool AguaLFrontNodeLiteralCode AguaLFrontNodeLiteralAccepted AguaLFrontLiteralCallFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_node_literal_call_frame stringKind fuel s a b values final:
 PoolOK(heap s)->invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(literalSourceNode stringKind)[a;b]s=Ok(values,final)->
 LiteralCallFrame(heap s)(heap final).
Proof.
 intros Pool Run;destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 assert(Lookup:lookup AguaCheckerSourceProgram(literalSourceNode stringKind)=Some(exactNodeLiteral stringKind(literalSourcePut stringKind)(literalSourceIntern stringKind))).
 { destruct stringKind;[exact checker_node_lit_str_lookup|exact checker_node_lit_lookup]. }
 destruct(node_literal_accepted stringKind AguaCheckerSourceProgram fuel(literalSourceNode stringKind)(literalSourcePut stringKind)(literalSourceIntern stringKind)s a b values final Lookup Run)
 as[_[putValues[written[returned[Put[Offset[Count[Intern Values]]]]]]]].
 destruct(checker_literal_put_allocation stringKind fuel s a b putValues written Pool Put)
 as[Locals[Write[WrittenPool[Prefix[size[PutValues Top]]]]]].
 exists(heap written);split;[exact Write|split;[exact Prefix|split]].
 - rewrite Top;pose proof(U_range size);lia.
 - rewrite PutValues in Intern;cbn[hd tl]in Intern.
   exact(checker_literal_intern_constructor_frame stringKind fuel written(poolTop(heap s))size returned final Intern).
Qed.
Print Assumptions checker_node_literal_call_frame.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontLiteralCallFrame.v').write_text(TEXT)
 print('Generated exact original literal-call memory footprint.')
if __name__=='__main__':main()
