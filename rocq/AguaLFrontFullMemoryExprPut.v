(** Actual dense/sparse expression insertion preserves old fully concrete
    meanings and installs the newly computed expression with a common budget. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindCode AguaLArenaMemoPutCode AguaLArenaMemoGrowCode
 AguaLFrontIdPut AguaLFrontNatIds AguaLFrontDecodedCalls AguaLFrontExprTable AguaLFrontFullMemoryExprTable
 AguaLArenaNameLevelState AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore
 AguaLFrontExprIdFrame AguaLFrontExprIdListFrame.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindCode AguaLArenaMemoPutCode AguaLArenaMemoGrowCode
 AguaLFrontIdPut AguaLFrontNatIds AguaLFrontDecodedCalls AguaLFrontExprTable AguaLFrontFullMemoryExprTable
 AguaLArenaNameLevelState AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore
 AguaLFrontExprIdFrame AguaLFrontExprIdListFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontFullMemoryExprPut.
Theorem front_full_memory_expr_put names levels lists graph p fuel name findName putName s i h value nf lf returned final handles values:
 lookup p name=Some(exactFrontIdPut 66(W 72)findName putName)->
 lookup p findName=Some(exactMemoFind(MemoSchema 74(W 68)))->
 lookup p putName=Some(exactMemoPut(MemoSchema 74(W 68))(memoGrowBlock(MemoSchema 74(W 68))))->
 FrontExprIdFrame(heap s)(heap final)->NameLevelState names levels(heap s)->
 UniverseListColumns(heap s)(universeListsOpen lists)(persistentUniverseLists lists)(scratchUniverseLists lists)->
 FrontFullMemoryExprTable levels graph(heap s)handles values->FullMemoryExprMeaning levels graph(heap s)nf lf h value->U h<4294967296->
 invoke p(exec p fuel)name[i;h]s=Ok(returned,final)->
 returned=[W 0] /\locals final=locals s /\
 FrontFullMemoryExprTable levels graph(heap final)((wordId i,h)::handles)((wordId i,value)::values).
Proof.
 intros PutFunction Find Put Frame State Lists[oldNF[oldLF[Table Decoded]]]Meaning Fits Run.
 pose proof(front_expr_id_shared_state names levels _ _ Frame State)as State'.
 pose proof(expr_id_list_columns _ _ _ _ _ Frame Lists)as Lists'.
 pose proof(universe_list_store_observed lists _ (proj1 Lists))as Observed.
 pose proof(universe_list_store_observed lists _ (proj1 Lists'))as Observed'.
 set(nextNF:=Nat.max oldNF nf);set(nextLF:=Nat.max oldLF lf).
 assert(Preserve:forall old v,FullMemoryExprMeaning levels graph(heap s)oldNF oldLF old v->
 FullMemoryExprMeaning levels graph(heap final)nextNF nextLF old v).
 { exact(full_memory_expr_meaning_extend names levels lists lists graph graph _ _ oldNF oldLF nextNF nextLF
 (state_names _ _ _ State)(state_names _ _ _ State')Observed Observed'(fun _ _ H=>H)(fun _ _ H=>H)(Nat.le_max_l _ _)(Nat.le_max_l _ _)). }
 assert(New:FullMemoryExprMeaning levels graph(heap final)nextNF nextLF h value).
 { exact(full_memory_expr_meaning_extend names levels lists lists graph graph _ _ nf lf nextNF nextLF
 (state_names _ _ _ State)(state_names _ _ _ State')Observed Observed'(fun _ _ H=>H)(fun _ _ H=>H)(Nat.le_max_r _ _)(Nat.le_max_r _ _)h value Meaning). }
 destruct(front_decoded_put Syntax.Expr(FullMemoryExprMeaning levels graph(heap s)oldNF oldLF)
 (FullMemoryExprMeaning levels graph(heap final)nextNF nextLF)p fuel name 66(W 72)(MemoSchema 74(W 68))findName putName
 s i h value returned final handles values PutFunction Find Put ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)
 ltac:(discriminate)ltac:(discriminate)Table Decoded Preserve New Fits Run)as[Returned[Locals[Updated Meanings]]].
 split;[exact Returned|split;[exact Locals|exists nextNF,nextLF;exact(conj Updated Meanings)]].
Qed.
End AguaLFrontFullMemoryExprPut.
Print Assumptions AguaLFrontFullMemoryExprPut.front_full_memory_expr_put.
