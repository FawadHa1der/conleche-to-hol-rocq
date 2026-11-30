(** Actual physical name-vector lookup agrees with source constructor lookup.
    Name comparisons are derived from canonical persistent stores. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLArenaNameGraph AguaLArenaNameStores
 AguaLFrontNameMeaning AguaLFrontPersistentNameEquality AguaLFrontInductiveFindLastIndex AguaLFrontInductiveConstructorSearch.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameGraph AguaLArenaNameStores
 AguaLFrontNameMeaning AguaLFrontPersistentNameEquality AguaLFrontInductiveFindLastIndex AguaLFrontInductiveConstructorSearch.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveNameVectorSearch.
Definition NameVector m base names:=forall index name,nth_error names index=Some name->
 FrontNameMeaning m(readWord m(tier0 71)(add base(W(Z.of_nat index))))name.
Theorem vector_prefix m base names name:NameVector m base(names++[name])->NameVector m base names.
Proof.
 intros Vector index value Found;apply Vector;rewrite nth_error_app1;[exact Found|apply nth_error_Some;rewrite Found;discriminate].
Qed.
Theorem physical_source graph m base target name names:
 NameStores graph m->nameScratchOpen graph=false->FrontNameMeaning m target name->NameVector m base names->
 lastIndex m base target(length names)=sourceLastIndex name names.
Proof.
 intros Stores Closed Target;induction names using rev_ind;intro Vector;[reflexivity|].
 rewrite app_length;cbn[length];rewrite Nat.add_1_r;cbn[lastIndex].
 assert(Current:FrontNameMeaning m(readWord m(tier0 71)(add base(W(Z.of_nat(length names)))) )x).
 { apply Vector;rewrite nth_error_app2 by lia;rewrite Nat.sub_diag;reflexivity. }
 rewrite(comparison graph m _ target x name Stores Closed Current Target),source_index_snoc.
 destruct(Syntax.Name_eqb x name);[reflexivity|apply IHnames;eapply vector_prefix;exact Vector].
Qed.
End AguaLFrontInductiveNameVectorSearch.
Print Assumptions AguaLFrontInductiveNameVectorSearch.physical_source.
