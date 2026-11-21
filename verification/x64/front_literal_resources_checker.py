#!/usr/bin/env python3
"""Maintain full pool and live literal slice resources through original node/apply calls."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFirstCallAccepted AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaSchemas AguaLArenaProtectedObservations AguaLArenaProtectedPool
 AguaLArenaLiteralRawRelation AguaLArenaLiteralPoolBounded AguaLFrontLiteralStoreFrame AguaLFrontNodeLiteralCode AguaLFrontNodeLiteralAccepted
 AguaLFrontExprLiteralAccepted AguaLFrontExprIdResources AguaLFrontExprIdListFrame
 AguaCheckerSourceProgram AguaCheckerFrontLiteralBounds AguaCheckerFrontLiteralPush AguaCheckerFrontLiteralIntern AguaCheckerFrontLiteralArena
 AguaCheckerFrontNodeLiteral AguaCheckerFrontExpression AguaCheckerFrontExprIdEffects.
Import ListNotations X64Words AguaL AguaLFirstCallAccepted AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaSchemas AguaLArenaProtectedObservations AguaLArenaProtectedPool
 AguaLArenaLiteralRawRelation AguaLArenaLiteralPoolBounded AguaLFrontLiteralStoreFrame AguaLFrontNodeLiteralCode AguaLFrontNodeLiteralAccepted
 AguaLFrontExprLiteralAccepted AguaLFrontExprIdResources AguaLFrontExprIdListFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Definition literalSourceNode(stringKind:bool):=if stringKind then "node_lit_str" else "node_lit".
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_node_literal_resources stringKind fuel s a b values final on persistent scratch:
 PoolOK(heap s)->LiteralPoolBounded(heap s)->LiteralRawStore(heap s)on persistent scratch->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(literalSourceNode stringKind)[a;b]s=Ok(values,final)->
 PoolOK(heap final) /\LiteralPoolBounded(heap final).
Proof.
 intros Pool Bounds Store Run;destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 assert(Lookup:lookup AguaCheckerSourceProgram(literalSourceNode stringKind)=Some(exactNodeLiteral stringKind(literalSourcePut stringKind)(literalSourceIntern stringKind))).
 { destruct stringKind;[exact checker_node_lit_str_lookup|exact checker_node_lit_lookup]. }
 destruct(node_literal_accepted stringKind AguaCheckerSourceProgram fuel(literalSourceNode stringKind)(literalSourcePut stringKind)(literalSourceIntern stringKind)s a b values final Lookup Run)
 as[_[putValues[written[returned[Put[Offset[Count[Intern Values]]]]]]]].
 destruct(checker_literal_put_allocation stringKind fuel s a b putValues written Pool Put)
 as[Locals[Write[WrittenPool[Prefix[size[PutValues Top]]]]]].
 pose proof(literal_store_pool_frame(heap s)(heap written)on persistent scratch Write Prefix Bounds Store)as AfterStore.
 assert(Monotone:U(poolTop(heap s))<=U(poolTop(heap written)))by(rewrite Top;pose proof(U_range size);lia).
 pose proof(literal_pool_bounded_string(heap s)(heap written)Write Monotone Bounds)as AfterBounds.
 rewrite PutValues in Intern;cbn[hd tl]in Intern.
 pose proof(checker_literal_intern_constructor_frame stringKind fuel written(poolTop(heap s))size returned final Intern)as Frame.
 split;[exact(protected_pool_ok CLit _ _ Frame WrittenPool)|].
 apply(checker_literal_intern_bounded stringKind fuel written(poolTop(heap s))size on persistent scratch returned final AfterStore AfterBounds);[rewrite Top;lia|exact Intern].
Qed.
Theorem checker_apply_literal_resources (stringKind:bool) fuel s index a b c returned final on persistent scratch:
 PoolOK(heap s)->LiteralPoolBounded(heap s)->LiteralRawStore(heap s)on persistent scratch->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"apply_expr"[if stringKind then W 17 else W 16;index;a;b;c]s=Ok(returned,final)->
 PoolOK(heap final) /\LiteralPoolBounded(heap final).
Proof.
 intros Pool Bounds Store Run;destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 destruct(checker_apply_expr_accepted fuel s(if stringKind then W 17 else W 16)index a b c returned final Run)
 as(Returned & Index & Fresh & nodeValues & afterNode & putValues & NodeRun & Fit & PutRun).
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ NodeRun)|].
 destruct(expr_node_literal_accepted stringKind AguaCheckerSourceProgram fuel "expr_node" "intern_bvar" "level_get" "intern_sort" "node_bin" "node_let" "node_proj" "node_const" "node_lit" "node_lit_str"s a b c nodeValues afterNode checker_expr_node_lookup NodeRun)
 as[child[Child Projection]].
 destruct(checker_node_literal_resources stringKind fuel s b c child afterNode on persistent scratch Pool Bounds Store Child)as[AfterPool AfterBounds].
 destruct(checker_front_expr_id_frame "expr_put"(Datatypes.S fuel)[index;hd(W 0)nodeValues]afterNode putValues final ltac:(vm_compute;auto)PutRun)as[PutLocals Frame].
 split;[exact(expr_id_pool_ok _ _ Frame AfterPool)|exact(expr_id_literal_bounded _ _ Frame AfterBounds)].
Qed.
Print Assumptions checker_node_literal_resources.
Print Assumptions checker_apply_literal_resources.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontLiteralResources.v').write_text(TEXT)
 print('Generated actual node/apply literal pool-resource and live-slice preservation.')
if __name__=='__main__':main()
