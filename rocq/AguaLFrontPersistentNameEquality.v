(** Handle comparisons coincide with decoded source-name comparisons in the
    persistent frontend state. Canonicality is derived from physical stores. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaNameGraph AguaLArenaNameStores
 AguaLArenaNameDenotation AguaLArenaNameDenotationProof AguaLArenaNameSyntax AguaLArenaNameMemorySyntax
 AguaLFrontNameMeaning AguaLArenaPersistentNameCanonical.
Import X64Words AguaL AguaLArenaNameGraph AguaLArenaNameStores AguaLArenaNameDenotation
 AguaLArenaNameDenotationProof AguaLArenaNameSyntax AguaLArenaNameMemorySyntax
 AguaLFrontNameMeaning AguaLArenaPersistentNameCanonical.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontPersistentNameEquality.
Theorem denotes_injective graph m name:NameStores graph m->nameScratchOpen graph=false->
 forall x y,NameDenotes graph x name->NameDenotes graph y name->x=y.
Proof.
 intros Stores Closed;induction name as[|parent IH component|parent IH number];intros x y X Y;
 inversion X;inversion Y;subst.
 - eapply view_injective;eassumption.
 - match goal with A:NameDenotes graph ?p parent,B:NameDenotes graph ?q parent|-_=>
     assert(Parents:p=q)by(eapply IH;eassumption);subst q end.
   eapply view_injective;eassumption.
 - match goal with A:NameDenotes graph ?p parent,B:NameDenotes graph ?q parent|-_=>
     assert(Parents:p=q)by(eapply IH;eassumption);subst q end.
   match goal with A:nameView graph x=Some(NodeNum ?p ?a),B:nameView graph y=Some(NodeNum ?p ?b)|-_=>
     assert(Numbers:a=b)by(apply U_injective;pose proof(U_range a);pose proof(U_range b);lia);subst b end.
   eapply view_injective;eassumption.
Qed.
Theorem handles_equal graph m x y name:NameStores graph m->nameScratchOpen graph=false->
 FrontNameMeaning m x name->FrontNameMeaning m y name->x=y.
Proof.
 intros Stores Closed[xf X][yf Y];eapply denotes_injective;[exact Stores|exact Closed|eapply name_memory_syntax_sound;[exact Stores|exact X]|eapply name_memory_syntax_sound;[exact Stores|exact Y]].
Qed.
Theorem comparison graph m x y left right:NameStores graph m->nameScratchOpen graph=false->
 FrontNameMeaning m x left->FrontNameMeaning m y right->eqb x y=Syntax.Name_eqb left right.
Proof.
 intros Stores Closed X Y;destruct(eqb x y)eqn:Equal.
 - apply eqb_spec in Equal;subst y;symmetry;apply Syntax.Name_eqb_eq.
   destruct X as[xf X],Y as[yf Y].
   pose proof(name_denotes_unique graph x(syntaxToName left)(syntaxToName right)
     (name_memory_syntax_sound graph m xf x left Stores X)(name_memory_syntax_sound graph m yf x right Stores Y))as Same.
   apply(f_equal nameToSyntax)in Same;rewrite !syntax_name_roundtrip in Same;exact Same.
 - symmetry;apply Syntax.Name_eqb_neq;intro Same;subst right.
   pose proof(handles_equal graph m x y left Stores Closed X Y)as Handles;subst y;rewrite X64Words.eqb_refl in Equal;discriminate.
Qed.
End AguaLFrontPersistentNameEquality.
Print Assumptions AguaLFrontPersistentNameEquality.comparison.
