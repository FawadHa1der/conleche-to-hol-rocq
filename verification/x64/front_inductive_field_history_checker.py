#!/usr/bin/env python3
"""Compose the actual ind_fields scratch footprint with full frontend and declaration preservation."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontTenSourceState AguaLFrontInductiveScratchFrame AguaLFrontInductiveScratchState
 AguaLFrontInitialParams AguaLFrontParamPutRoom AguaLFrontDeclRowMeaning AguaLFrontDeclRowLifetime
 AguaLFrontDeclLiveFrame AguaLFrontDeclArena AguaCheckerSourceProgram AguaCheckerFrontInductiveFieldFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontTenSourceState AguaLFrontInductiveScratchFrame AguaLFrontInductiveScratchState
 AguaLFrontInitialParams AguaLFrontParamPutRoom AguaLFrontDeclRowMeaning AguaLFrontDeclRowLifetime
 AguaLFrontDeclLiveFrame AguaLFrontDeclArena.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add sub.
Theorem checker_inductive_field_history names levels lists graph persistent scratch fuel s position returned final
 handles nameHandles levelHandles raw declarations:
 ParamReady(heap s)->TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->
 DeclarationArena levels(heap s)declarations->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_fields"[position]s=Ok(returned,final)->
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 DeclarationArena levels(heap final)declarations/\ParamReady(heap final)/\
 (forall a,AguaL.bytes(heap final)a=AguaL.bytes(heap s)a)/\(forall a,globals(heap final)a=globals(heap s)a).
Proof.
 intros Ready State[Count Rows]Run.
 pose proof(checker_inductive_field_frame "ind_fields" fuel[position]s returned final checker_inductive_field_root_member Run)as Frame.
 assert(After:TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw).
 { eapply inductive_scratch_source_state;try exact State;try exact Frame;reflexivity. }
 assert(Decls:words(heap final)(tier0 67)=words(heap s)(tier0 67)).
 { apply(word_store_arrays _ _ _ Frame);cbn[arr tier0];simpl;intuition discriminate. }
 assert(Params:words(heap final)(tier0 68)=words(heap s)(tier0 68)).
 { apply(word_store_arrays _ _ _ Frame);cbn[arr tier0];simpl;intuition discriminate. }
 split;[exact After|split;[split|split]].
 - unfold declarationCount,readWord in *;rewrite Decls;exact Count.
 - intros index declaration Read.
   assert(Row:declarationRow(heap final)(W(Z.of_nat index))=declarationRow(heap s)(W(Z.of_nat index))).
   { unfold declarationRow,readWord;rewrite Decls;reflexivity. }
   unfold LiveDeclarationRow;rewrite Row.
   exact(live_declaration_words_frame names levels lists graph persistent scratch(heap s)(heap final)handles nameHandles levelHandles raw
   (declarationRow(heap s)(W(Z.of_nat index)))declaration State After Params(Rows index declaration Read)).
 - exact(param_ready_array(heap s)(heap final)Params Ready).
 - split;[apply(word_store_bytes _ _ _ Frame)|apply(word_store_globals _ _ _ Frame)].
Qed.
Print Assumptions checker_inductive_field_history.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontInductiveFieldHistory.v').write_text(TEXT)
 print('Generated actual inductive field parser full source-state and old-declaration lifetime preservation.')
if __name__=='__main__':main()
