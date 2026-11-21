#!/usr/bin/env python3
"""Derive exact permanent destination and shared parameter lifetime from original ind_cv."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontParamPutRoom AguaLFrontParamPutReady AguaLFrontParamPutPrefix AguaLFrontParamSlice
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentWords
 AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentExtension
 AguaCheckerSourceProgram AguaCheckerFrontInductivePermanentEntries AguaCheckerFrontDeclCv
 AguaCheckerFrontDeclCvAllocation AguaCheckerFrontParamPut.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontParamPutRoom AguaLFrontParamPutReady AguaLFrontParamPutPrefix AguaLFrontParamSlice
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentWords
 AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentExtension.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_cv_storage fuel s q n ps ty returned final:
 PermanentOwned(heap s)q(W 4)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"ind_cv"[q;n;ps;ty]s=Ok(returned,final)->
 returned=[W 0]/\locals final=locals s/\PermanentExtension(heap s)(heap final)q(W 4)/\
 exists nh th base count loaded,
 base=readWord(heap s)(tier0 68)(W 0)/\
 U(readWord(heap final)(tier0 68)(W 0))=U base+U count/\
 final=State(permanentWords(heap loaded)q 0[nh;add base(W 1);count;th])(locals loaded)/\
 ParamSlice(heap final)base count/\ParamReady(heap loaded)/\
 PermanentPreserved(heap loaded)(heap final)q(W 4).
Proof.
 intros Owned Run.
 destruct(checker_inductive_cv_prefix fuel s q n ps ty returned final Run)
 as[nh[th[base[count[loaded[Load[Returned Final]]]]]]].
 destruct(checker_decl_cv_allocation fuel s n ps ty _ loaded(proj1 Owned)Load)
 as[nh'[th'[base'[count'[Values[Base[Header[Slice[Growth[Prefix Array]]]]]]]]]].
 injection Values as <- <- <- <-.
 destruct(checker_decl_cv_calls fuel s n ps ty _ loaded Load)
 as(_&_&nh'&th'&pv&NameCall&TypeCall&ParamsCall&Values).
 destruct(checker_lp_put_execution fuel s ps pv loaded ParamsCall)as[Locals Model].
 pose proof(proj1(param_put_model_ready fuel(heap s)ps pv(heap loaded)(proj1 Owned)Model))as Ready.
 pose proof(proj2(checker_lp_put_storage fuel s ps pv loaded ParamsCall))as Written.
 assert(LoadedOwned:PermanentOwned(heap loaded)q(W 4))by(eapply permanent_owned_growth;[exact Owned|exact Ready|exact Growth]).
 assert(Preserved:PermanentPreserved(heap loaded)(heap final)q(W 4)).
 { rewrite Final;cbn[heap];apply permanent_words_preserved;[exact LoadedOwned|change(0+4<=4);lia]. }
 split;[exact Returned|split;[rewrite Final;cbn[locals];exact Locals|split]].
 - constructor.
   + exact(permanent_preserved_owned _ _ _ _ Preserved).
   + rewrite(permanent_preserved_header _ _ _ _ Preserved);exact Growth.
   + eapply word_store_trans;[exact(permanent_parameter_frame _ _ Written Array)|exact(permanent_preserved_frame _ _ _ _ Preserved)].
   + intros index Inside Outside;rewrite(permanent_preserved_outside _ _ _ _ Preserved index Outside);apply Prefix;exact Inside.
 - exists nh,th,base,count,loaded;split;[symmetry;exact Base|split;[rewrite(permanent_preserved_header _ _ _ _ Preserved);exact Header|split;[exact Final|split]]].
   + unfold ParamSlice;rewrite(permanent_preserved_header _ _ _ _ Preserved);exact Slice.
   + split;assumption.
Qed.
Print Assumptions checker_inductive_cv_storage.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontInductiveCvStorage.v').write_text(TEXT)
 print('Generated actual ind_cv parameter allocation, permanent prefix lifetime and exact final memory.')
if __name__=='__main__':main()
