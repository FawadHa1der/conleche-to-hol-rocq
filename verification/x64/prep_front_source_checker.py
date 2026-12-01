#!/usr/bin/env python3
"""Connect the original initialized prep_front call to exact source front selection."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 text=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax SourcePrepareFront X64Words AguaL AguaLArenaMemory AguaLArenaNameGraphExtension
 AguaLFrontTenSourceState AguaLFrontFullDeclarationArena AguaLFrontParamPutRoom AguaLPrepFrontWriteMeaning
 AguaLPrepareCandidateMeaning AguaLPrepareOutput AguaLPrepFront AguaCheckerPrepareLookupFrame AguaCheckerPrepFront AguaCheckerPrepFrontState
 AguaCheckerPrepFrontSourceTrace AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameGraphExtension AguaLFrontTenSourceState
 AguaLFrontFullDeclarationArena AguaLFrontParamPutRoom AguaLPrepFrontWriteMeaning AguaLPrepareCandidateMeaning AguaLPrepareOutput AguaLPrepFront.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_prep_front_trace_geometry pre total out used index m final:
 PrepFrontRun AguaCheckerSourceProgram "decl_key" pre total out used index m final->
 PreparationWorkspace m out used total->PreparationWorkspace final out used total.
Proof.
 intro Trace;induction Trace as[index m Done|index m k start returned after final Inside Heap Call Tail IH];intro Geometry;[exact Geometry|].
 apply IH,preparation_workspace_write.
 destruct(checker_prepare_lookup_frame "decl_key" k[index]start returned after checker_prepare_lookup_decl_key_member Call)
 as(_ & _ & Workspace & _);rewrite Heap in Workspace.
 unfold PreparationWorkspace in *;rewrite Workspace;exact Geometry.
Qed.
Theorem checker_prep_front_source names levels lists graph persistent scratch handles nameHandles levelHandles raw
 (prefix suffix:list Declaration) fuel s pre out used values final:
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 ParamReady(heap s)->FullDeclarationArena levels(heap s)(prefix++suffix)->readWord(heap s)(tier0 1)(W 1)=W 0->
 U pre=Z.of_nat(List.length prefix)->PreparationWorkspace(heap s)out used(fullDeclarationCount(heap s))->
 (forall index,U index<U(fullDeclarationCount(heap s))->readWord(heap s)(tier0 200)(add used index)=W 0)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"prep_front"
 [pre;fullDeclarationCount(heap s);out;used;W 0]s=Ok(values,final)->
 values=[W 0]/\locals final=locals s/\exists names' output remaining,
 NameViewsExtend names names'/\TenSourceState names' levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 ParamReady(heap final)/\FullDeclarationArena levels(heap final)(prefix++suffix)/\readWord(heap final)(tier0 1)(W 1)=W 0/\
 SourcePrepareFront.front prefix suffix=(output,remaining)/\
 preparationRemaining(heap final)used(List.length prefix)suffix=remaining/\
 PreparationOutput(heap final)out(W 0)(prefix++suffix)output.
Proof.
 intros Before Params Arena Flag Pre Geometry Zero Run.
 assert(Prefix:U pre<=U(fullDeclarationCount(heap s))).
 { rewrite Pre,(proj1 Arena),app_length,Nat2Z.inj_add;lia. }
 destruct(checker_prep_front_state names levels lists graph persistent scratch handles nameHandles levelHandles raw(prefix++suffix)
 fuel pre(fullDeclarationCount(heap s))out used(W 0)s values final Before Params Arena Flag Prefix Run)
 as[Values[Locals[names'[Views[After[ParamsAfter[ArenaAfter FlagAfter]]]]]]].
 destruct(checker_prep_front fuel pre(fullDeclarationCount(heap s))out used(W 0)s values final Run)as[_[_ Trace]].
 destruct(checker_prep_front_trace_source levels lists graph persistent scratch handles nameHandles levelHandles raw
 pre(fullDeclarationCount(heap s))out used(W 0)(heap s)(heap final)Trace prefix suffix[]prefix names
 eq_refl eq_refl Pre eq_refl Before Params Arena Flag Geometry)as[output[remaining[Front[Remain Output]]]].
 assert(Initial:preparationRemaining(heap s)used(List.length prefix)suffix=suffix).
 { apply(preparation_remaining_initial(heap s)used(fullDeclarationCount(heap s))(List.length prefix)suffix).
   - rewrite(proj1 Arena),app_length,Nat2Z.inj_add;lia.
   - exact Zero. }
 rewrite Initial in Front.
 split;[exact Values|split;[exact Locals|exists names',output,remaining;exact(conj Views(conj After(conj ParamsAfter(conj ArenaAfter(conj FlagAfter(conj Front(conj Remain Output)))))))]].
Qed.
Print Assumptions checker_prep_front_source.
'''
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerPrepFrontSource.v').write_text(text)
 print('Generated initialized original prep_front source and retained-state correspondence.')
if __name__=='__main__':main()
