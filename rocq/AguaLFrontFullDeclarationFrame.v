(** Every older ordinary or inductive declaration keeps its full meaning
    under a concrete old-prefix frame and retained name/expression readbacks. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontNameMeaning AguaLFrontParamPutRoom AguaLFrontParamPutPrefix
 AguaLFrontParamPutValues AguaLFrontParamSlice AguaLFrontDeclRowMeaning AguaLFrontDeclRowLifetime AguaLFrontDeclPushGeometry
 AguaLFrontInductiveReadbackFrame AguaLFrontInductiveRowPrefix AguaLFrontFullDeclarationRow.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontNameMeaning AguaLFrontParamPutRoom AguaLFrontParamPutPrefix
 AguaLFrontParamPutValues AguaLFrontParamSlice AguaLFrontDeclRowMeaning AguaLFrontDeclRowLifetime AguaLFrontDeclPushGeometry
 AguaLFrontInductiveReadbackFrame AguaLFrontInductiveRowPrefix AguaLFrontFullDeclarationRow.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontFullDeclarationFrame.
Theorem ordinary_row_prefix levels nextLevels m final row declaration:
 InductiveReadbackFrame levels nextLevels m final->ParamReady m->
 ParamPrefix m final(readWord m(tier0 68)(W 0))->
 U(readWord m(tier0 68)(W 0))<=U(readWord final(tier0 68)(W 0))->
 (forall field,0<=field<8->readWord final(tier0 67)(declField row field)=readWord m(tier0 67)(declField row field))->
 LiveDeclarationRow levels m row declaration->LiveDeclarationRow nextLevels final row declaration.
Proof.
 intros[Names Exprs]Ready Prefix Growth Fields Old.
 assert(Row:declarationRow final row=declarationRow m row).
 { unfold declarationRow;apply map_ext_in;intros field Member;apply in_seq in Member;apply Fields;lia. }
 unfold LiveDeclarationRow in *;rewrite Row;destruct Old as[[cv[value[[Name[Params Ty]][Form Body]]]]Slice].
 split;[exists cv,value;split|eapply param_slice_monotone;[exact Slice|exact Growth]].
 - split;[apply Names;exact Name|split].
   + rewrite(param_slice_words_frame m final _ _ Ready Slice Prefix);clear -Params Names.
     induction Params;constructor;auto.
   + apply Exprs;exact Ty.
 - split;[exact Form|intro Has;apply Exprs,Body;exact Has].
Qed.
Theorem full_declaration_row_prefix levels nextLevels m final row declaration:
 InductiveReadbackFrame levels nextLevels m final->ParamReady m->ParamReady final->
 ParamPrefix m final(readWord m(tier0 68)(W 0))->
 U(readWord m(tier0 68)(W 0))<=U(readWord final(tier0 68)(W 0))->
 (forall field,0<=field<8->readWord final(tier0 67)(declField row field)=readWord m(tier0 67)(declField row field))->
 FullDeclarationRow levels m row declaration->FullDeclarationRow nextLevels final row declaration.
Proof.
 intros Frame Before After Prefix Growth Fields[Ordinary|[infos[params[lower[Decode Meaning]]]]].
 - left;exact(ordinary_row_prefix levels nextLevels m final row declaration Frame Before Prefix Growth Fields Ordinary).
 - right;exists infos,params,lower;split;[exact Decode|].
   exact(live_inductive_row_prefix levels nextLevels m final row lower infos params Frame After Prefix Growth Fields Meaning).
Qed.
End AguaLFrontFullDeclarationFrame.
Print Assumptions AguaLFrontFullDeclarationFrame.full_declaration_row_prefix.
