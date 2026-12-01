(** The physical name scan computes source membership when its actual row
    names are interpreted by the canonical persistent name stores. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLArenaNameGraph AguaLArenaNameStores
 AguaLFrontNameMeaning AguaLFrontPersistentNameEquality AguaLDeclDeclaresRows.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameGraph AguaLArenaNameStores
 AguaLFrontNameMeaning AguaLFrontPersistentNameEquality AguaLDeclDeclaresRows.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLDeclNameSequence.
Fixpoint DeclNameSequence m base index names:Prop:=match names with
 |[]=>True
 |name::rest=>FrontNameMeaning m(readWord m(tier0 68)(add(readWord m(tier0 68)(add base index))(W 1)))name/\
   DeclNameSequence m base(add index(W 1))rest
 end.
Lemma source_name_equal_sym left right:Syntax.Name_eqb left right=Syntax.Name_eqb right left.
Proof.
 destruct(Syntax.Name_eqb left right)eqn:L, (Syntax.Name_eqb right left)eqn:R;try reflexivity;
 apply Syntax.Name_eqb_eq in L||apply Syntax.Name_eqb_neq in L;
 apply Syntax.Name_eqb_eq in R||apply Syntax.Name_eqb_neq in R;congruence.
Qed.
Theorem decl_names_source graph m base key name names index:
 NameStores graph m->nameScratchOpen graph=false->FrontNameMeaning m key name->DeclNameSequence m base index names->
 declDeclaresRows(List.length names)m base key index=Syntax.Name_mem name names.
Proof.
 intros Stores Closed Key;revert index;induction names as[|head names IH];intros index Sequence;[reflexivity|].
 destruct Sequence as[Head Rest];cbn[List.length declDeclaresRows Syntax.Name_mem].
 rewrite(comparison graph m _ key head name Stores Closed Head Key),source_name_equal_sym.
 destruct(Syntax.Name_eqb name head);[reflexivity|cbn[orb];apply IH;exact Rest].
Qed.
Lemma word_nat_next n:add(W 1)(W(Z.of_nat n))=W(Z.of_nat(Datatypes.S n)).
Proof.
 unfold add;rewrite !U_W;change(W(1+(Z.of_nat n)mod wordModulus)=W(Z.of_nat(Datatypes.S n))).
 rewrite Z.add_comm,W_add_mod,Nat2Z.inj_succ;f_equal;lia.
Qed.
Theorem decl_name_sequence_vector m base names:
 forall index,
 (forall offset name,nth_error names offset=Some name->
  FrontNameMeaning m(readWord m(tier0 68)(add(readWord m(tier0 68)(add base(add index(W(Z.of_nat offset)))))(W 1)))name)->
 DeclNameSequence m base index names.
Proof.
 induction names as[|head names IH];intros index Vector;[exact I|split].
 - pose proof(Vector 0%nat head eq_refl)as Head;change(W(Z.of_nat 0))with(W 0)in Head;rewrite add_zero in Head;exact Head.
 - apply IH;intros offset name Found.
   pose proof(Vector(Datatypes.S offset)name Found)as Reading.
   rewrite add_assoc,word_nat_next;exact Reading.
Qed.
End AguaLDeclNameSequence.
Print Assumptions AguaLDeclNameSequence.decl_names_source.
Print Assumptions AguaLDeclNameSequence.decl_name_sequence_vector.
