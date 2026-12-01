(** Exact published cell copies lift the checked output-vector meanings to
    a complete relocated declaration arena, including every inductive row. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLFrontParamPutRoom AguaLFrontParamPutPrefix
 AguaLFrontInductiveReadbackFrame AguaLFrontFullDeclarationArena AguaLFrontFullDeclarationRelocation AguaLFrontDeclPushGeometry
 AguaLPrepareOutput AguaLPrepareOutputLookup AguaLPrepareUsedMeaning.
Import X64Words AguaL AguaLArenaMemory AguaLFrontParamPutRoom AguaLFrontParamPutPrefix AguaLFrontInductiveReadbackFrame
 AguaLFrontFullDeclarationArena AguaLFrontDeclPushGeometry AguaLPrepareOutput AguaLPrepareUsedMeaning.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPreparePublishedArena.
Local Opaque U W add readWord.
Theorem arena levels nextLevels m final declarations output out count:
 InductiveReadbackFrame levels nextLevels m final->ParamReady m->ParamReady final->
 ParamPrefix m final(readWord m(tier0 68)(W 0))->
 U(readWord m(tier0 68)(W 0))<=U(readWord final(tier0 68)(W 0))->
 FullDeclarationArena levels m declarations->PreparationOutput m out(W 0)declarations output->
 U count=Z.of_nat(List.length output)->readWord final(tier0 67)(W 0)=count->
 (forall query field,U query<U count->0<=field<8->
  readWord final(tier0 67)(declField query field)=readWord m(tier0 67)(declField(readWord m(tier0 200)(add out query))field))->
 FullDeclarationArena nextLevels final output.
Proof.
 intros Frame Ready AfterReady Prefix Growth Arena Output Count Header Fields;split.
 - unfold fullDeclarationCount;rewrite Header;exact Count.
 - intros position declaration Found.
   pose proof(AguaLPrepareOutputLookup.zero_at m out declarations output count position declaration Count Output Found)as Selected.
   pose proof(proj2 Arena _ _ Selected)as Original.
   rewrite Z2Nat.id in Original by(pose proof(U_range(readWord m(tier0 200)(add out(W(Z.of_nat position)))));lia).
   rewrite W_U in Original.
   assert(Inside:(position<List.length output)%nat)by(apply nth_error_Some;rewrite Found;discriminate).
   assert(Index:U(W(Z.of_nat position))=Z.of_nat position)by(apply(preparation_index_unsigned count position);rewrite Count;lia).
   apply(AguaLFrontFullDeclarationRelocation.full_row levels nextLevels m final
     (readWord m(tier0 200)(add out(W(Z.of_nat position))))(W(Z.of_nat position))declaration Frame Ready AfterReady Prefix Growth).
   + intros field Field;apply Fields;[rewrite Index,Count;lia|exact Field].
   + exact Original.
Qed.
End AguaLPreparePublishedArena.
Print Assumptions AguaLPreparePublishedArena.arena.
