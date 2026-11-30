(** Complete old inductive rows remain live after later declarations and
    source-graph extensions; their pointer table and all reachable records
    are retained from their original allocated bounds. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLFrontParamPutRoom AguaLFrontParamPutPrefix
 AguaLFrontDeclPushGeometry AguaLFrontDeclRowMeaning AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry
 AguaLFrontInductivePermanentWords AguaLFrontInductiveInstallMap AguaLFrontInductiveRowMeaning AguaLFrontInductiveLiveRow
 AguaLFrontInductiveReadbackFrame AguaLFrontInductivePrefixRead AguaLFrontInductiveInfoPrefix.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontParamPutRoom AguaLFrontParamPutPrefix
 AguaLFrontDeclPushGeometry AguaLFrontDeclRowMeaning AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry
 AguaLFrontInductivePermanentWords AguaLFrontInductiveInstallMap AguaLFrontInductiveRowMeaning AguaLFrontInductiveLiveRow
 AguaLFrontInductiveReadbackFrame AguaLFrontInductivePrefixRead AguaLFrontInductiveInfoPrefix.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRowPrefix.
Local Opaque U W add.
Theorem permanent_info_vector_prefix levels nextLevels m final lower base count infos:
 InductiveReadbackFrame levels nextLevels m final->ParamReady final->
 ParamPrefix m final(readWord m(tier0 68)(W 0))->
 U(readWord m(tier0 68)(W 0))<=U(readWord final(tier0 68)(W 0))->
 PermanentOwned m base count->U count=Z.of_nat(List.length infos)->
 PermanentInfoVector levels m lower base infos->PermanentInfoVector nextLevels final lower base infos.
Proof.
 intros Readback Ready Prefix Growth Owned Count Vector index info Found.
 destruct(Vector index info Found)as[q[Read Meaning]];exists q;split.
 - assert(Inside:(index<List.length infos)%nat)by(apply nth_error_Some;rewrite Found;discriminate).
   rewrite(permanent_prefix_cell _ _ _ _ (W(Z.of_nat index))Owned Prefix);[exact Read|].
   rewrite(permanent_offset_unsigned count index);rewrite Count;lia.
 - exact(permanent_info_prefix levels nextLevels m final lower q info Readback Ready Prefix Growth Meaning).
Qed.
Theorem live_inductive_row_prefix levels nextLevels m final row lower infos params:
 InductiveReadbackFrame levels nextLevels m final->ParamReady final->
 ParamPrefix m final(readWord m(tier0 68)(W 0))->
 U(readWord m(tier0 68)(W 0))<=U(readWord final(tier0 68)(W 0))->
 (forall field,0<=field<8->readWord final(tier0 67)(declField row field)=readWord m(tier0 67)(declField row field))->
 LivePermanentIndRow levels m row lower infos params->LivePermanentIndRow nextLevels final row lower infos params.
Proof.
 intros Readback Ready Prefix Growth Fields[Meaning TableOwned].
 destruct Meaning as[base[count[parameterWord[Row[Count[Params Vector]]]]]].
 assert(Base:readWord m(tier0 67)(declField row 2)=base).
 { pose proof(f_equal(fun values=>nth 2 values(W 0))Row)as Cell;cbn[declarationRow seq map nth]in Cell;exact Cell. }
 assert(Size:readWord m(tier0 67)(declField row 3)=count).
 { pose proof(f_equal(fun values=>nth 3 values(W 0))Row)as Cell;cbn[declarationRow seq map nth]in Cell;exact Cell. }
 rewrite Base,Size in TableOwned;split.
 - exists base,count,parameterWord;split.
   + unfold declarationRow in Row|-*;rewrite <-Row;apply map_ext_in;intros field Member;apply in_seq in Member.
     apply Fields;lia.
   + split;[exact Count|split;[exact Params|]].
     exact(permanent_info_vector_prefix levels nextLevels m final lower base count infos Readback Ready Prefix Growth TableOwned Count Vector).
 - rewrite(Fields 2 ltac:(lia)),(Fields 3 ltac:(lia)),Base,Size.
   eapply permanent_owned_growth;[exact TableOwned|exact Ready|exact Growth].
Qed.
End AguaLFrontInductiveRowPrefix.
Print Assumptions AguaLFrontInductiveRowPrefix.live_inductive_row_prefix.
