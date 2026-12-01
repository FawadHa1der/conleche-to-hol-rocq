(** The actual candidate test and the source unused-row predicate have
    identical truth values at each live original declaration index. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax SourcePrepareFront X64Words AguaL AguaLArenaMemory AguaLDeclSourceNames
 AguaLPrepareSourcePick AguaLPrepareIndexedRows AguaLPrepareUsedMeaning AguaLPrepFront AguaLPrepFrontWriteMeaning.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLDeclSourceNames AguaLPrepareSourcePick AguaLPrepareIndexedRows
 AguaLPrepareUsedMeaning AguaLPrepFront AguaLPrepFrontWriteMeaning.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPrepareCandidateMeaning.
Definition preparationRemaining m used first ds:=map snd(unusedRows(preparationUsed m used)(indexedRows first ds)).
Theorem preparation_candidate_lookup count m used name declarations index declaration:
 Z.of_nat index<U count->nth_error declarations index=Some declaration->
 sourcePrepCandidate m used name declarations(W(Z.of_nat index))=
 negb(preparationUsed m used index)&&SourcePrepareFront.declares name declaration.
Proof.
 intros Bound Found;unfold sourcePrepCandidate,preparationUsed.
 rewrite(preparation_index_unsigned count index Bound),Nat2Z.id,Found,negb_involutive;reflexivity.
Qed.
Theorem unused_rows_ext rows used other:
 (forall item,In item rows->used(fst item)=other(fst item))->unusedRows used rows=unusedRows other rows.
Proof.
 intro Same;unfold unusedRows;apply filter_ext_in;intros item Member;rewrite(Same item Member);reflexivity.
Qed.
Theorem preparation_remaining_workspace m final used first ds:
 words final(tier0 200)=words m(tier0 200)->preparationRemaining final used first ds=preparationRemaining m used first ds.
Proof.
 intro Frame;unfold preparationRemaining;f_equal;apply unused_rows_ext;intros item Member;apply preparation_used_workspace;exact Frame.
Qed.
Theorem preparation_remaining_found m out used total index chosen first ds:
 PreparationWorkspace m out used total->U index<U total->U chosen<U total->
 Z.of_nat(first+List.length ds)<=U total->add chosen(W 1)<>W 0->
 preparationRemaining(prepFrontWrite m out used index(add chosen(W 1)))used first ds=
 map snd(unusedRows(fun query=>Nat.eqb query(Z.to_nat(U chosen))||preparationUsed m used query)(indexedRows first ds)).
Proof.
 intros Geometry Index Chosen End Nonzero;unfold preparationRemaining;f_equal;apply unused_rows_ext;intros item Member.
 pose proof(proj1(Forall_forall _ _)(indexed_rows_bounds first ds)item Member)as[Low High].
 apply(preparation_used_found m out used total index chosen(fst item)Geometry Index Chosen);[lia|exact Nonzero].
Qed.
Theorem preparation_remaining_missing m out used total index first ds:
 PreparationWorkspace m out used total->U index<U total->Z.of_nat(first+List.length ds)<=U total->
 preparationRemaining(prepFrontWrite m out used index(W 0))used first ds=preparationRemaining m used first ds.
Proof.
 intros Geometry Index End;unfold preparationRemaining;f_equal;apply unused_rows_ext;intros item Member.
 pose proof(proj1(Forall_forall _ _)(indexed_rows_bounds first ds)item Member)as[Low High].
 apply(preparation_used_missing m out used total index(fst item)Geometry Index);lia.
Qed.
End AguaLPrepareCandidateMeaning.
Print Assumptions AguaLPrepareCandidateMeaning.preparation_remaining_found.
