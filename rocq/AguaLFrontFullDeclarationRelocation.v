(** Moving all eight physical declaration cells preserves both ordinary
    declarations and complete inductive blocks, including owned parameters. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontNameMeaning AguaLFrontParamPutRoom AguaLFrontParamPutPrefix
 AguaLFrontParamPutValues AguaLFrontParamSlice AguaLFrontDeclRowMeaning AguaLFrontDeclRowLifetime AguaLFrontDeclPushGeometry
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry AguaLFrontInductiveRowMeaning AguaLFrontInductiveLiveRow
 AguaLFrontInductiveReadbackFrame AguaLFrontInductiveRowPrefix AguaLFrontFullDeclarationRow.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontNameMeaning AguaLFrontParamPutRoom AguaLFrontParamPutPrefix
 AguaLFrontParamPutValues AguaLFrontParamSlice AguaLFrontDeclRowMeaning AguaLFrontDeclRowLifetime AguaLFrontDeclPushGeometry
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry AguaLFrontInductiveRowMeaning AguaLFrontInductiveLiveRow
 AguaLFrontInductiveReadbackFrame AguaLFrontInductiveRowPrefix AguaLFrontFullDeclarationRow.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontFullDeclarationRelocation.
Theorem ordinary levels nextLevels m final source target declaration:
 InductiveReadbackFrame levels nextLevels m final->ParamReady m->
 ParamPrefix m final(readWord m(tier0 68)(W 0))->
 U(readWord m(tier0 68)(W 0))<=U(readWord final(tier0 68)(W 0))->
 (forall field,0<=field<8->readWord final(tier0 67)(declField target field)=readWord m(tier0 67)(declField source field))->
 LiveDeclarationRow levels m source declaration->LiveDeclarationRow nextLevels final target declaration.
Proof.
 intros[Names Exprs]Ready Prefix Growth Fields Old.
 assert(Row:declarationRow final target=declarationRow m source).
 { unfold declarationRow;apply map_ext_in;intros field Member;apply in_seq in Member;apply Fields;lia. }
 unfold LiveDeclarationRow in *;rewrite Row;destruct Old as[[cv[value[[Name[Params Ty]][Form Body]]]]Slice].
 split;[exists cv,value;split|eapply param_slice_monotone;[exact Slice|exact Growth]].
 - split;[apply Names;exact Name|split].
   + rewrite(param_slice_words_frame m final _ _ Ready Slice Prefix);clear -Params Names.
     induction Params;constructor;auto.
   + apply Exprs;exact Ty.
 - split;[exact Form|intro Has;apply Exprs,Body;exact Has].
Qed.
Theorem inductive levels nextLevels m final source target lower infos params:
 InductiveReadbackFrame levels nextLevels m final->ParamReady final->
 ParamPrefix m final(readWord m(tier0 68)(W 0))->
 U(readWord m(tier0 68)(W 0))<=U(readWord final(tier0 68)(W 0))->
 (forall field,0<=field<8->readWord final(tier0 67)(declField target field)=readWord m(tier0 67)(declField source field))->
 LivePermanentIndRow levels m source lower infos params->LivePermanentIndRow nextLevels final target lower infos params.
Proof.
 intros Readback Ready Prefix Growth Fields[Meaning TableOwned].
 destruct Meaning as[base[count[parameterWord[Row[Count[Params Vector]]]]]].
 assert(Base:readWord m(tier0 67)(declField source 2)=base).
 { pose proof(f_equal(fun values=>nth 2 values(W 0))Row)as Cell;cbn[declarationRow seq map nth]in Cell;exact Cell. }
 assert(Size:readWord m(tier0 67)(declField source 3)=count).
 { pose proof(f_equal(fun values=>nth 3 values(W 0))Row)as Cell;cbn[declarationRow seq map nth]in Cell;exact Cell. }
 rewrite Base,Size in TableOwned;split.
 - exists base,count,parameterWord;split.
   + unfold declarationRow in Row|-*;rewrite <-Row;apply map_ext_in;intros field Member;apply in_seq in Member;apply Fields;lia.
   + split;[exact Count|split;[exact Params|]].
     exact(permanent_info_vector_prefix levels nextLevels m final lower base count infos Readback Ready Prefix Growth TableOwned Count Vector).
 - rewrite(Fields 2 ltac:(lia)),(Fields 3 ltac:(lia)),Base,Size.
   eapply permanent_owned_growth;[exact TableOwned|exact Ready|exact Growth].
Qed.
Theorem full_row levels nextLevels m final source target declaration:
 InductiveReadbackFrame levels nextLevels m final->ParamReady m->ParamReady final->
 ParamPrefix m final(readWord m(tier0 68)(W 0))->
 U(readWord m(tier0 68)(W 0))<=U(readWord final(tier0 68)(W 0))->
 (forall field,0<=field<8->readWord final(tier0 67)(declField target field)=readWord m(tier0 67)(declField source field))->
 FullDeclarationRow levels m source declaration->FullDeclarationRow nextLevels final target declaration.
Proof.
 intros Frame Before After Prefix Growth Fields[Ordinary|[infos[params[lower[Decode Meaning]]]]].
 - left;exact(ordinary levels nextLevels m final source target declaration Frame Before Prefix Growth Fields Ordinary).
 - right;exists infos,params,lower;split;[exact Decode|].
   exact(inductive levels nextLevels m final source target lower infos params Frame After Prefix Growth Fields Meaning).
Qed.
End AguaLFrontFullDeclarationRelocation.
Print Assumptions AguaLFrontFullDeclarationRelocation.full_row.
