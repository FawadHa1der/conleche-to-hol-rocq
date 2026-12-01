(** Physical first-unused-match search and its concrete stores implement
    exactly SourcePrepareFront.pick on the current unused user stream. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax SourcePrepareFront X64Words AguaL AguaLArenaMemory AguaLFrontFullDeclarationArena
 AguaLDeclSourceNames AguaLPrepareIndexedChoice AguaLPrepareCandidateMeaning AguaLPrepareUsedMeaning AguaLPrepFront AguaLPrepFrontWriteMeaning.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontFullDeclarationArena AguaLDeclSourceNames
 AguaLPrepareIndexedChoice AguaLPrepareCandidateMeaning AguaLPrepareUsedMeaning AguaLPrepFront AguaLPrepFrontWriteMeaning.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPrepareSearchPick.
Theorem source_candidate_prior count m used name prefix suffix chosen:
 U count=Z.of_nat(List.length(prefix++suffix))->
 (forall candidate,Z.of_nat(List.length prefix)<=U candidate<U chosen->sourcePrepCandidate m used name(prefix++suffix)candidate=false)->
 U chosen<=U count->
 forall index value,(List.length prefix<=index<Z.to_nat(U chosen))%nat->
 nth_error suffix(index-List.length prefix)=Some value->preparationUsed m used index=false->SourcePrepareFront.declares name value=false.
Proof.
 intros Count Earlier Limit index value Range Found Unused.
 assert(ChosenNat:Z.of_nat(Z.to_nat(U chosen))=U chosen)by(apply Z2Nat.id;exact(proj1(U_range chosen))).
 assert(Bound:Z.of_nat index<U count)by lia.
 assert(Full:nth_error(prefix++suffix)index=Some value)by(rewrite nth_error_app2 by lia;exact Found).
 pose proof(Earlier(W(Z.of_nat index))ltac:(rewrite(preparation_index_unsigned count index Bound);lia))as No.
 rewrite(preparation_candidate_lookup count m used name(prefix++suffix)index value Bound Full),Unused in No;exact No.
Qed.
Theorem preparation_source_found levels m prefix suffix used out index chosen name:
 FullDeclarationArena levels m(prefix++suffix)->
 PreparationWorkspace m out used(fullDeclarationCount m)->U index<U(fullDeclarationCount m)->
 Z.of_nat(List.length prefix)<=U chosen<U(fullDeclarationCount m)->add chosen(W 1)<>W 0->
 sourcePrepCandidate m used name(prefix++suffix)chosen=true->
 (forall candidate,Z.of_nat(List.length prefix)<=U candidate<U chosen->sourcePrepCandidate m used name(prefix++suffix)candidate=false)->
 exists declaration,nth_error(prefix++suffix)(Z.to_nat(U chosen))=Some declaration/\
 SourcePrepareFront.pick name(preparationRemaining m used(List.length prefix)suffix)=
 (Some declaration,preparationRemaining(prepFrontWrite m out used index(add chosen(W 1)))used(List.length prefix)suffix).
Proof.
 intros Arena Geometry Index Range Nonzero Match Earlier.
 pose proof(proj1 Arena)as Count.
 destruct(full_arena_word_row levels m(prefix++suffix)chosen Arena(proj2 Range))as[declaration[Found Row]].
 assert(ChosenNat:Z.of_nat(Z.to_nat(U chosen))=U chosen)by(apply Z2Nat.id;exact(proj1(U_range chosen))).
 assert(Word:W(Z.of_nat(Z.to_nat(U chosen)))=chosen)by(rewrite ChosenNat;apply W_U).
 assert(Bound:Z.of_nat(Z.to_nat(U chosen))<U(fullDeclarationCount m))by(rewrite ChosenNat;exact(proj2 Range)).
 pose proof(preparation_candidate_lookup(fullDeclarationCount m)m used name(prefix++suffix)(Z.to_nat(U chosen))declaration Bound Found)as Test.
 rewrite Word in Test;rewrite Test in Match;apply andb_true_iff in Match;destruct Match as[Unused Declared];apply negb_true_iff in Unused.
 assert(Low:(List.length prefix<=Z.to_nat(U chosen))%nat)by lia.
 assert(Suffix:nth_error suffix(Z.to_nat(U chosen)-List.length prefix)=Some declaration)by(rewrite <-nth_error_app2 by exact Low;exact Found).
 exists declaration;split;[exact Found|].
 rewrite(preparation_remaining_found m out used(fullDeclarationCount m)index chosen(List.length prefix)suffix Geometry Index(proj2 Range)
   ltac:(rewrite Count,app_length;lia)Nonzero).
 unfold preparationRemaining.
 pose proof(indexed_choice(List.length prefix)suffix(Z.to_nat(U chosen)-List.length prefix)declaration(preparationUsed m used)name
   Suffix ltac:(replace(List.length prefix+(Z.to_nat(U chosen)-List.length prefix))%nat with(Z.to_nat(U chosen))by lia;exact Unused)Declared)as Pick.
 replace(List.length prefix+(Z.to_nat(U chosen)-List.length prefix))%nat with(Z.to_nat(U chosen))in Pick by lia.
 apply Pick;intros query value Inside Read Used.
 exact(source_candidate_prior(fullDeclarationCount m)m used name prefix suffix chosen Count Earlier ltac:(lia)query value Inside Read Used).
Qed.
Theorem preparation_source_missing levels m prefix suffix used out index name:
 FullDeclarationArena levels m(prefix++suffix)->
 PreparationWorkspace m out used(fullDeclarationCount m)->U index<U(fullDeclarationCount m)->
 (forall candidate,Z.of_nat(List.length prefix)<=U candidate<U(fullDeclarationCount m)->sourcePrepCandidate m used name(prefix++suffix)candidate=false)->
 SourcePrepareFront.pick name(preparationRemaining m used(List.length prefix)suffix)=
 (None,preparationRemaining(prepFrontWrite m out used index(W 0))used(List.length prefix)suffix).
Proof.
 intros Arena Geometry Index Missing;pose proof(proj1 Arena)as Count.
 rewrite(preparation_remaining_missing m out used(fullDeclarationCount m)index(List.length prefix)suffix Geometry Index ltac:(rewrite Count,app_length;lia)).
 unfold preparationRemaining;apply indexed_choice_missing;intros query value Inside Read Used.
 apply(source_candidate_prior(fullDeclarationCount m)m used name prefix suffix(fullDeclarationCount m)Count Missing ltac:(lia)query value);try assumption.
 rewrite Count,app_length,Nat2Z.id;exact Inside.
Qed.
End AguaLPrepareSearchPick.
Print Assumptions AguaLPrepareSearchPick.preparation_source_found.
Print Assumptions AguaLPrepareSearchPick.preparation_source_missing.
