#!/usr/bin/env python3
"""Prove rich ExportC constant-value meaning after actual permanent installation."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Frontend Syntax ScanTypes ExportC X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontUtf8Declarations AguaLFrontSourcePayloadNatural AguaLFrontSourceConstantPayload
 AguaLFrontNameMeaning AguaLFrontParamPutRoom AguaLFrontParamPutPrefix AguaLFrontParamPutValues AguaLFrontParamSlice AguaLFrontParamArrayFrame
 AguaLFrontDeclRowMeaning AguaLFrontDeclMeaningFrame AguaLFrontDeclSourceState
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentWords
 AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentFrame AguaLFrontInductiveCvMeaning
 AguaCheckerSourceProgram AguaCheckerFrontInductivePermanentEntries AguaCheckerFrontDeclCvSource AguaCheckerFrontDeclCvAllocation.
Import ListNotations ScanTypes X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontUtf8Declarations AguaLFrontSourcePayloadNatural AguaLFrontSourceConstantPayload
 AguaLFrontNameMeaning AguaLFrontParamPutRoom AguaLFrontParamPutPrefix AguaLFrontParamPutValues AguaLFrontParamSlice AguaLFrontParamArrayFrame
 AguaLFrontDeclRowMeaning AguaLFrontDeclMeaningFrame AguaLFrontDeclSourceState
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentWords
 AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentFrame AguaLFrontInductiveCvMeaning.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_cv_source names levels lists graph persistent scratch fuel s q n ps ty record returned final handles nameHandles levelHandles raw rich:
 PermanentOwned(heap s)q(W 4)->
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles raw->Utf8State raw rich->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->NaturalValue n(cvName record)->NaturalValue ty(cvType record)->
 ListPointer(heap s)ps(cvLevelParams record)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"ind_cv"[q;n;ps;ty]s=Ok(returned,final)->
 returned=[W 0]/\locals final=locals s/\PermanentOwned(heap final)q(W 4)/\
 TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw/\
 exists decoded,ExportC.cvOf(ExportC.stateLk rich)record=inr decoded/\PermanentCvMeaning levels(heap final)q decoded.
Proof.
 intros Owned State Utf8 Size N T Pointer Run.
 destruct(checker_inductive_cv_prefix fuel s q n ps ty returned final Run)
 as[nh[th[base[count[loaded[Load[Returned Final]]]]]]].
 pose proof(checker_decl_cv_source names levels lists graph persistent scratch fuel s n ps ty record _ loaded handles nameHandles levelHandles raw rich
 (proj1 Owned)State Utf8 Size N T Pointer Load)as Source.
 destruct Source as[Locals[Ready[Prefix[LoadedState[nh'[th'[base'[count'[cv[decoded[nf[lf[ef[Values[Name[Params[Expr[Rich[Decode Length]]]]]]]]]]]]]]]]]]].
 injection Values as <- <- <- <-.
 destruct(checker_decl_cv_allocation fuel s n ps ty _ loaded(proj1 Owned)Load)
 as[nh'[th'[base'[count'[Values[Base[Header[Slice[Growth[Prefix' Array]]]]]]]]]].
 injection Values as <- <- <- <-.
 assert(LoadedOwned:PermanentOwned(heap loaded)q(W 4))by(eapply permanent_owned_growth;[exact Owned|exact Ready|exact Growth]).
 assert(Preserved:PermanentPreserved(heap loaded)(heap final)q(W 4)).
 { rewrite Final;cbn[heap];apply permanent_words_preserved;[exact LoadedOwned|change(0+4<=4);lia]. }
 assert(FinalState:TenSourceState names levels lists graph persistent scratch(heap final)handles nameHandles levelHandles raw).
 { eapply decl_source_state;try exact LoadedState;try reflexivity;apply permanent_declaration_frame;exact(permanent_preserved_frame _ _ _ _ Preserved). }
 split;[exact Returned|split;[rewrite Final;cbn[locals];exact Locals|split;[exact(permanent_preserved_owned _ _ _ _ Preserved)|split;[exact FinalState|]]]].
 exists decoded;split;[exact Rich|exists nh,th,base,count,cv;split].
 - unfold PermanentCvFields;rewrite Final;cbn[heap].
   pose proof(permanent_words_value [nh;add base(W 1);count;th](heap loaded)q(W 4)0)as Fields.
   specialize(Fields 0%nat nh LoadedOwned ltac:(change(0+4<=4);lia)eq_refl).
   split;[exact Fields|split;[|split]];
   first[exact(permanent_words_value [nh;add base(W 1);count;th](heap loaded)q(W 4)0 1 _ LoadedOwned ltac:(change(0+4<=4);lia)eq_refl)|
   exact(permanent_words_value [nh;add base(W 1);count;th](heap loaded)q(W 4)0 2 _ LoadedOwned ltac:(change(0+4<=4);lia)eq_refl)|
   exact(permanent_words_value [nh;add base(W 1);count;th](heap loaded)q(W 4)0 3 _ LoadedOwned ltac:(change(0+4<=4);lia)eq_refl)].
 - split.
   + unfold ParamSlice in *;rewrite(permanent_preserved_header _ _ _ _ Preserved);exact Slice.
   + split.
     * exact(declaration_name_frame names levels lists graph persistent scratch _ _ handles nameHandles levelHandles raw LoadedState FinalState nh _ Name).
     * split.
       -- rewrite(permanent_parameter_words _ _ q(W 4)base count Preserved Ready Slice).
          ++ induction Params;constructor;[exact(declaration_name_frame names levels lists graph persistent scratch _ _ handles nameHandles levelHandles raw LoadedState FinalState _ _ H)|exact IHParams].
          ++ destruct Owned as[_[Positive Span]];rewrite Base in Span;lia.
       -- split;[eapply declaration_expression_frame;[exact LoadedState|exact FinalState|exists nf,lf,ef;exact Expr]|exact Decode].
Qed.
Print Assumptions checker_inductive_cv_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontInductiveCvSource.v').write_text(TEXT)
 print('Generated rich ExportC meaning of the actual permanent constant-value installation.')
if __name__=='__main__':main()
