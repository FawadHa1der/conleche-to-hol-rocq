#!/usr/bin/env python3
"""Bind complete ordinary declaration execution to exact pinned source."""
import argparse, hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLFrontIdAccepted AguaLFrontApplyDeclCode AguaLFrontApplyDeclRun
 AguaLFrontDeclKindAccepted AguaCheckerSourceProgram AguaCheckerFrontDeclKind AguaCheckerFrontExpression AguaCheckerFrontSparseRead @PART@.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLFrontIdAccepted AguaLFrontApplyDeclCode AguaLFrontApplyDeclRun AguaLFrontDeclKindAccepted.
Open Scope string_scope.
Unset Implicit Arguments.
Theorem checker_apply_decl_definition:AguaCheckerSourceFn@INDEX@=exactApplyDecl "decl_cv" "decl_kind" "expr_get" "decl_push".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_apply_decl_lookup:lookup AguaCheckerSourceProgram "apply_decl"=
 Some(exactApplyDecl "decl_cv" "decl_kind" "expr_get" "decl_push").
Proof. rewrite <-checker_apply_decl_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_apply_decl_execution fuel s tag n ps ty value hint height flags:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"apply_decl"[tag;n;ps;ty;value;hint;height;flags]s=
 applyDeclRun AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"decl_cv" "decl_kind" "expr_get" "decl_push"
 tag n ps ty value hint height flags s.
Proof. apply apply_decl_run;exact checker_apply_decl_lookup. Qed.
Theorem checker_apply_decl_calls fuel s tag n ps ty value hint height flags returned final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"apply_decl"[tag;n;ps;ty;value;hint;height;flags]s=Ok(returned,final)->
 exists cvv sc kv vh pushed,
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"decl_cv"[n;ps;ty]s=Ok(cvv,sc) /\
 DeclKindAccepted tag hint height flags kv /\
 (if declHasValue(hd(W 0)kv)then
 value<>W 18446744073709551615 /\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"expr_get"[value]sc=Ok([vh],sc)
 else vh=W 0) /\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"decl_push"
 [hd(W 0)kv;hd(W 0)cvv;hd(W 0)(tl(tl cvv));hd(W 0)(tl(tl(tl cvv)));hd(W 0)(tl cvv);vh;hd(W 0)(tl kv);height]sc=
 Ok(pushed,final) /\returned=[W 0].
Proof.
 intro Run;rewrite checker_apply_decl_execution in Run;unfold applyDeclRun in Run.
 destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"decl_cv"[n;ps;ty]s)
 as[[cvv sc]|error]eqn:CV;cbn[bind]in Run;[|discriminate].
 destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"decl_kind"[tag;hint;height;flags]sc)
 as[[kv sk]|error]eqn:Kind;cbn[bind]in Run;[|discriminate].
 destruct(checker_decl_kind_success fuel sc tag hint height flags kv sk Kind)as[Same Accepted];subst sk.
 destruct(declHasValue(hd(W 0)kv))eqn:Has.
 - destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"expr_get"[value]sc)
   as[[vv sv]|error]eqn:Value;cbn[bind]in Run;[|discriminate].
   destruct(front_id_get_accepted AguaCheckerSourceProgram fuel "expr_get" 66(W 72)(MemoSchema 74(W 68))"esp_find"sc value vv sv
   checker_expr_get_lookup checker_esp_find_lookup Value)as[Same[Allowed[vh Values]]];subst sv vv;cbn[hd]in Run.
   destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"decl_push"
   [hd(W 0)kv;hd(W 0)cvv;hd(W 0)(tl(tl cvv));hd(W 0)(tl(tl(tl cvv)));hd(W 0)(tl cvv);vh;hd(W 0)(tl kv);height]sc)
   as[[pushed sp]|error]eqn:Push;cbn[bind]in Run;[|discriminate].
   injection Run as Returned Final;subst returned final;exists cvv,sc,kv,vh,pushed;rewrite Has;repeat split;assumption||reflexivity.
 - cbn[bind hd]in Run.
   destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"decl_push"
   [hd(W 0)kv;hd(W 0)cvv;hd(W 0)(tl(tl cvv));hd(W 0)(tl(tl(tl cvv)));hd(W 0)(tl cvv);W 0;hd(W 0)(tl kv);height]sc)
   as[[pushed sp]|error]eqn:Push;cbn[bind]in Run;[|discriminate].
   injection Run as Returned Final;subst returned final;exists cvv,sc,kv,(W 0),pushed;rewrite Has;repeat split;assumption||reflexivity.
Qed.
Print Assumptions checker_apply_decl_execution.
Print Assumptions checker_apply_decl_calls.
'''
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);args=p.parse_args()
    source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
    _,functions=read_program(source);index=next(i for i,f in enumerate(functions)if f[0]=='apply_decl')
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/'AguaCheckerFrontApplyDecl.v').write_text(TEXT.replace('@PART@',f'AguaCheckerSourcePart{index//32:03d}').replace('@INDEX@',f'{index:04d}'))
    print('Generated exact ordinary declaration application with derived classifier, value and append calls.')
if __name__=='__main__':main()
