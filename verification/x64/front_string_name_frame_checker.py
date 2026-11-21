#!/usr/bin/env python3
"""Prove the exact pool-writing string-name wrapper preserves all previous expression resources."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPool AguaLFrontApplyStrCode AguaLFrontNonExprCallFrame
 AguaCheckerSourceProgram AguaCheckerFrontApplyStr AguaCheckerFrontLiteralBounds AguaCheckerFrontNStrApplyNonExpr.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPool AguaLFrontApplyStrCode AguaLFrontNonExprCallFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque U W AguaCheckerSourceProgram exec invoke.
Theorem checker_apply_str_body_frame fuel state signal final:PoolOK(heap state)->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(applyStrBody "str_put_esc" "apply_nstr")state=Ok(signal,final)->
 NonExprCallFrame(heap state)(heap final).
Proof.
 intros Pool Run;cbn[applyStrBody step evalC evalCmp evalE bind]in Run.
 destruct(eqb(locals state 2)(W 0))eqn:Nonzero;cbn[step evalE bind]in Run;[discriminate|].
 cbn[evalArgs evalE bind]in Run.
 destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_put_esc"[locals state 2;locals state 3]state)
 as[[pvalues ps]|error]eqn:Put;cbn[bind]in Run;[|discriminate].
 destruct(checker_literal_put_allocation true fuel state(locals state 2)(locals state 3)pvalues ps Pool Put)
 as[Locals[Write[AfterPool[Prefix[count[Values Top]]]]]].
 subst pvalues;cbn[setLocs setLoc locals Nat.eqb hd tl step evalC evalE evalCmp evalBin bind applyStrTier applyStrOffset]in Run.
 match type of Run with context[if ?guard then _ else _]=>destruct guard eqn:Guard1 end;
 cbn[bind step evalC evalE evalCmp evalBin]in Run;[discriminate|].
 match type of Run with context[if ?guard then _ else _]=>destruct guard eqn:Guard2 end;
 cbn[bind step evalArgs evalE]in Run;[discriminate|].
 cbn[setLocs setLoc locals Nat.eqb hd tl]in Run;rewrite Locals in Run.
 set(ready:=setLoc(setLoc ps 5(poolTop(heap state)))6 count)in *.
 destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"apply_nstr"
 [locals state 0;locals state 1;poolTop(heap state);count]ready)as[[values after]|error]eqn:Apply;
 cbn[bind]in Run;[|discriminate].
 pose proof(checker_apply_nstr_nonexpr_frame fuel _ ready values after Apply)as Frame.
 cbn[step evalArgs evalE bind]in Run;injection Run as Signal Output;subst signal final.
 exists(heap ps);split;[exact Write|split;[exact Prefix|split]].
 - rewrite Top;pose proof(U_range count);lia.
 - exact(conj AfterPool Frame).
Qed.
Theorem checker_apply_str_call_frame fuel s idx pre start ending returned final:PoolOK(heap s)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"apply_str"[idx;pre;start;ending]s=Ok(returned,final)->
 NonExprCallFrame(heap s)(heap final).
Proof.
 intros Pool Run;apply invoke_body with(fd:=exactApplyStr "str_put_esc" "apply_nstr")in Run;[|exact checker_apply_str_lookup].
 destruct Run as[r[last[Body[Values Final]]]];destruct fuel as[|fuel];[discriminate|].
 subst final;exact(checker_apply_str_body_frame fuel(State(heap s)(localsInit[idx;pre;start;ending]))r last Pool Body).
Qed.
Print Assumptions checker_apply_str_call_frame.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontStringNameFrame.v').write_text(TEXT)
 print('Generated actual pool-writing string-name application resource preservation.')
if __name__=='__main__':main()
