#!/usr/bin/env python3
"""Prove original vi_rec_idx traversal implements complete source index validation."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax ExportC X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
 AguaLArenaNameGraph AguaLArenaNameStores AguaLArenaExprObservation AguaLFrontNameMeaning AguaLFirstCallAccepted
 AguaLFrontDeclRowMeaning AguaLInductiveTelescope AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveExprVector
 AguaLFrontInductiveRecIndexCode AguaLFrontInductiveRecIndexSource AguaCheckerSourceProgram AguaCheckerFrontInductiveRecIndexTest.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
 AguaLArenaNameGraph AguaLArenaNameStores AguaLArenaExprObservation AguaLFrontNameMeaning AguaLFirstCallAccepted
 AguaLFrontDeclRowMeaning AguaLInductiveTelescope AguaLFrontInductiveNameVectorSearch AguaLFrontInductiveExprVector
 AguaLFrontInductiveRecIndexCode AguaLFrontInductiveRecIndexSource.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Definition recIndexArgs owner indices params count nameBase typeBase budget start:=
 [owner;W(Z.of_nat indices);W(Z.of_nat params);W(Z.of_nat count);nameBase;typeBase;budget;W(Z.of_nat start)].
Local Opaque AguaCheckerSourceProgram exec invoke U W add eqb viRecIndexTest.
Theorem checker_inductive_rec_indices names levels graph fuel:
 forall s ownerHandle owner params indices nameBase typeBase budget start typeNames types returned final,
 NameStores names(heap s)->nameScratchOpen names=false->ExprObserved graph(heap s)->FrontNameMeaning(heap s)ownerHandle owner->
 NameVector(heap s)nameBase typeNames->ExprVector levels(heap s)typeBase types->List.length typeNames=List.length types->
 Z.of_nat(List.length typeNames)<wordModulus->Z.of_nat start<wordModulus->
 Z.of_nat params<1000000000000000000->Z.of_nat indices<1000000000000000000->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"vi_rec_idx"
 (recIndexArgs ownerHandle indices params(List.length typeNames)nameBase typeBase budget start)s=Ok(returned,final)->
 final=s/\returned=[W 0]/\IndicesCheckedFrom start owner params indices typeNames types.
Proof.
 induction fuel as[|fuel IH];intros s ownerHandle owner params indices nameBase typeBase budget start typeNames types returned final
 Stores Closed Observed Owner Names Types Length CountBound StartBound ParamsBound IndicesBound Run.
 - exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run).
 - apply invoke_body with(fd:=exactViRecIndex)in Run;[|exact checker_inductive_rec_index_lookup].
   destruct Run as[signal[last[Body[Returned Final]]]].
   change(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)viRecIndexBody
    (State(heap s)(localsInit(recIndexArgs ownerHandle indices params(List.length typeNames)nameBase typeBase budget start)))=Ok(signal,last))in Body.
   set(initial:=State(heap s)(localsInit(recIndexArgs ownerHandle indices params(List.length typeNames)nameBase typeBase budget start)))in *.
   unfold viRecIndexBody in Body;cbn[step evalC evalCmp evalE evalBin evalArgs bind initial heap locals localsInit nth recIndexArgs]in Body.
   rewrite !U_W,!Z.mod_small in Body by lia.
   destruct(Z.leb(Z.of_nat(List.length typeNames))(Z.of_nat start))eqn:Done;cbn[bind]in Body.
   + apply Z.leb_le in Done;injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned.
     split;[destruct s;reflexivity|split;[exact Returned|]].
     intros index name value Index Name Value.
     assert((index<List.length typeNames)%nat)by(apply nth_error_Some;rewrite Name;discriminate);lia.
   + apply Z.leb_gt in Done.
     assert(StartCount:(start<List.length typeNames)%nat)by lia.
     destruct(nth_error typeNames start)as[name|]eqn:Name;[|apply nth_error_None in Name;lia].
     destruct(nth_error types start)as[value|]eqn:Value;[|apply nth_error_None in Value;lia].
     change(bind(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)viRecIndexTest initial)
       (fun result=>let '(sig,st):=result in match sig with Normal=>
       step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)
       (Seq(Call[10%nat]"vi_rec_idx"[Var 0;Var 1;Var 2;Var 3;Var 4;Var 5;Var 6;Binary BAdd(Var 7)(Const(W 1))])(Return[Const(W 0)]))st
       | _=>Ok(sig,st)end)=Ok(signal,last))in Body.
     destruct(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)viRecIndexTest initial)
      as[[testSignal checked]|error]eqn:Test;cbn[bind]in Body;[|discriminate].
     destruct(checker_inductive_rec_index_test names levels graph fuel initial owner name value params indices testSignal checked
       Stores Closed Observed Owner(Names start name Name)(Types start value Value)eq_refl eq_refl ParamsBound IndicesBound Test)
       as[TestSignal[CheckedHeap[Frame Current]]];subst testSignal;cbn[step evalE evalBin evalArgs bind]in Body.
     repeat rewrite Frame in Body by lia.
     cbn[initial locals localsInit nth recIndexArgs]in Body;rewrite successor_word in Body.
     match type of Body with context[invoke ?program ?continuation "vi_rec_idx" ?args ?state]=>
       destruct(invoke program continuation "vi_rec_idx" args state)as[[values after]|error]eqn:Call
     end;cbn[bind]in Body;[|discriminate].
     destruct(IH checked ownerHandle owner params indices nameBase typeBase budget(Datatypes.S start)typeNames types values after
       ltac:(now rewrite CheckedHeap)Closed ltac:(now rewrite CheckedHeap)ltac:(now rewrite CheckedHeap)
       ltac:(now rewrite CheckedHeap)ltac:(now rewrite CheckedHeap)Length CountBound ltac:(rewrite Nat2Z.inj_succ;lia)
       ParamsBound IndicesBound Call)as[After[Values Tail]].
     subst after values;cbn[step evalArgs evalE bind]in Body;injection Body as Signal Last;subst signal last final;cbn[retVal]in Returned.
     split;[cbn[setLocs setLoc heap];rewrite CheckedHeap;destruct s;reflexivity|split;[exact Returned|]].
     intros index n ty Bound N Ty;destruct(Nat.eq_dec index start)as[Same|Other].
     * subst index;rewrite Name in N;rewrite Value in Ty;injection N as N';injection Ty as Ty';subst n ty;exact Current.
     * exact(Tail index n ty ltac:(lia)N Ty).
Qed.
Theorem checker_inductive_rec_indices_source names levels graph fuel s rn ownerHandle owner params indices nameBase typeBase budget typeNames types returned final:
 NameStores names(heap s)->nameScratchOpen names=false->ExprObserved graph(heap s)->FrontNameMeaning(heap s)ownerHandle owner->
 NameVector(heap s)nameBase typeNames->ExprVector levels(heap s)typeBase types->List.length typeNames=List.length types->
 Z.of_nat(List.length typeNames)<wordModulus->Z.of_nat params<1000000000000000000->Z.of_nat indices<1000000000000000000->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"vi_rec_idx"
 (recIndexArgs ownerHandle indices params(List.length typeNames)nameBase typeBase budget 0)s=Ok(returned,final)->
 final=s/\returned=[W 0]/\ExportC.validateIndices rn owner params indices typeNames types=inr tt.
Proof.
 intros Stores Closed Observed Owner Names Types Length CountBound ParamsBound IndicesBound Run.
 destruct(checker_inductive_rec_indices names levels graph fuel s ownerHandle owner params indices nameBase typeBase budget 0 typeNames types returned final
 Stores Closed Observed Owner Names Types Length CountBound ltac:(unfold wordModulus;lia)ParamsBound IndicesBound Run)
 as[Final[Returned Checked]].
 split;[exact Final|split;[exact Returned|eapply indices_checked_source;[exact Length|exact Checked]]].
Qed.
Print Assumptions checker_inductive_rec_indices_source.
'''
def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('output',type=Path);args=parser.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 args.output.mkdir(parents=True,exist_ok=True);(args.output/'AguaCheckerFrontInductiveRecIndex.v').write_text(TEXT)
 print('Generated complete original vi_rec_idx traversal and source validateIndices endpoint.')
if __name__=='__main__':main()
