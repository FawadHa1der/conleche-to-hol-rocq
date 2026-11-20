#!/usr/bin/env python3
"""Bind exact expression dispatch, application and freshness to the pinned checker."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA

HEADER=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindCode
 AguaLFrontIdFresh AguaLFrontIdGet AguaLFrontIdPut AguaLFrontExprNodeCode AguaLFrontExprNodeRun
 AguaLFrontApplyExprCode AguaLFrontApplyExprRun AguaLFrontApplyExprFresh
 AguaLFrontNatIds AguaLFrontSourceLineResultPayload AguaLFrontSourceLinePayload AguaLFrontSourcePayloadNatural
 ScanTypes AguaCheckerSourceProgram @PARTS@.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindCode
 AguaLFrontIdFresh AguaLFrontIdGet AguaLFrontIdPut AguaLFrontExprNodeCode AguaLFrontExprNodeRun
 AguaLFrontApplyExprCode AguaLFrontApplyExprRun AguaLFrontApplyExprFresh
 AguaLFrontNatIds AguaLFrontSourceLineResultPayload AguaLFrontSourceLinePayload AguaLFrontSourcePayloadNatural ScanTypes.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
'''
BODY=r'''Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_expr_node_run fuel s tag a b c:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"expr_node"[tag;a;b;c]s=
 exprNodeRun AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)
 "intern_bvar" "level_get" "intern_sort" "node_bin" "node_let" "node_proj" "node_const" "node_lit" "node_lit_str" tag a b c s.
Proof. apply expr_node_run;exact checker_expr_node_lookup. Qed.
Theorem checker_apply_expr_run fuel s tag index a b c:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"apply_expr"[tag;index;a;b;c]s=
 exprApplyRun AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"expr_fresh" "expr_node" "expr_put" tag index a b c s.
Proof. apply expr_apply_run;exact checker_apply_expr_lookup. Qed.
Theorem checker_apply_expr_accepted fuel s tag index a b c returned final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"apply_expr"[tag;index;a;b;c]s=Ok(returned,final)->
 returned=[W 0] /\ index<>W 18446744073709551615 /\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"expr_fresh"[index]s=Ok([W 0],s) /\
 exists nodeValues afterNode putValues,
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"expr_node"[tag;a;b;c]s=Ok(nodeValues,afterNode) /\
 U(hd(W 0)nodeValues)<4294967296 /\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"expr_put"[index;hd(W 0)nodeValues]afterNode=Ok(putValues,final).
Proof.
 intro Run;exact(expr_apply_fresh AguaCheckerSourceProgram fuel "apply_expr" "expr_fresh" "expr_node" "expr_put"
 (W 72)(MemoSchema 74(W 68))"esp_find"s tag index a b c returned final
 checker_apply_expr_lookup checker_expr_fresh_lookup checker_esp_find_lookup Run).
Qed.
Theorem checker_apply_expr_source_index fuel s m i record tag index a b c returned final:
 LineOutputWords m(LRExpr i record)tag index a b c->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"apply_expr"[tag;index;a;b;c]s=Ok(returned,final)->
 wordId index=i.
Proof.
 intros[Index Payload]Run.
 destruct(checker_apply_expr_accepted fuel s tag index a b c returned final Run)as[Returned[Allowed Rest]].
 exact(Index Allowed).
Qed.
Print Assumptions checker_expr_node_run.
Print Assumptions checker_apply_expr_run.
Print Assumptions checker_apply_expr_accepted.
Print Assumptions checker_apply_expr_source_index.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source)
 defs={
 'expr_node':'exactExprNode "intern_bvar" "level_get" "intern_sort" "node_bin" "node_let" "node_proj" "node_const" "node_lit" "node_lit_str"',
 'apply_expr':'exactApplyExpr "expr_fresh" "expr_node" "expr_put"',
 'expr_fresh':'exactFrontIdFresh (W 72) "esp_find"',
 'expr_get':'exactFrontIdGet 66 (W 72) 74 "esp_find"',
 'expr_put':'exactFrontIdPut 66 (W 72) "esp_find" "esp_put"',
 'esp_find':'exactMemoFind (MemoSchema 74 (W 68))'}
 ids={n:next(i for i,f in enumerate(functions)if f[0]==n)for n in defs}
 text=HEADER.replace('@PARTS@',' '.join(f'AguaCheckerSourcePart{i:03d}'for i in sorted({i//32 for i in ids.values()})))
 for name,d in defs.items():
  text+=f'''Theorem checker_{name}_definition:AguaCheckerSourceFn{ids[name]:04d}={d}.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_{name}_lookup:lookup AguaCheckerSourceProgram "{name}"=Some({d}).
Proof. rewrite <-checker_{name}_definition;vm_compute;reflexivity. Qed.
'''
 a.output.mkdir(parents=True,exist_ok=True)
 (a.output/'AguaCheckerFrontExpression.v').write_text(text+BODY)
 print('Generated exact expression dispatch, real accepted child executions and direct source index.')
if __name__=='__main__':main()
