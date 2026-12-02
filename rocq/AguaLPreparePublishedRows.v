(** Relocate complete ordered row meanings after the actual hoist pass.
    This avoids reconstructing source positions from structural declarations. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLFrontParamPutRoom AguaLFrontParamPutPrefix
 AguaLFrontInductiveReadbackFrame AguaLFrontFullDeclarationArena AguaLFrontFullDeclarationRelocation AguaLFrontDeclPushGeometry
 AguaLHoistOrderedRows AguaLPrepareUsedMeaning.
Import X64Words AguaL AguaLArenaMemory AguaLFrontParamPutRoom AguaLFrontParamPutPrefix AguaLFrontInductiveReadbackFrame
 AguaLFrontFullDeclarationArena AguaLFrontDeclPushGeometry AguaLHoistOrderedRows AguaLPrepareUsedMeaning.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPreparePublishedRows.
Local Opaque U W add readWord.
Theorem arena levels nextLevels m final output out count:
 InductiveReadbackFrame levels nextLevels m final->ParamReady m->ParamReady final->
 ParamPrefix m final(readWord m(tier0 68)(W 0))->
 U(readWord m(tier0 68)(W 0))<=U(readWord final(tier0 68)(W 0))->
 OrderedRows levels m out output->
 U count=Z.of_nat(List.length output)->readWord final(tier0 67)(W 0)=count->
 (forall query field,U query<U count->0<=field<8->
  readWord final(tier0 67)(declField query field)=readWord m(tier0 67)(declField(readWord m(tier0 200)(add out query))field))->
 FullDeclarationArena nextLevels final output.
Proof.
 intros Frame Ready AfterReady Prefix Growth Rows Count Header Fields;split.
 - unfold fullDeclarationCount;rewrite Header;exact Count.
 - intros position declaration Found.
   destruct(Rows position declaration Found)as[row[Read Original]].
   assert(Inside:(position<List.length output)%nat)by(apply nth_error_Some;rewrite Found;discriminate).
   assert(Index:U(W(Z.of_nat position))=Z.of_nat position)by(apply(preparation_index_unsigned count position);rewrite Count;lia).
   apply(AguaLFrontFullDeclarationRelocation.full_row levels nextLevels m final row(W(Z.of_nat position))declaration
    Frame Ready AfterReady Prefix Growth).
   + intros field Field;rewrite(Fields(W(Z.of_nat position))field ltac:(rewrite Index,Count;lia)Field),Read;reflexivity.
   + exact Original.
Qed.
End AguaLPreparePublishedRows.
Print Assumptions AguaLPreparePublishedRows.arena.
