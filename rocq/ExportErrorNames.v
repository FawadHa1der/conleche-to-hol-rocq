(** Metadata validation reports only names resolved from the valid name table. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax ScanTypes Scan ExportC ExportNameValidity ExportErrorData.
Import ListNotations ScanTypes ExportC ExportErrorData.
Unset Implicit Arguments.
Module ExportErrorNames.
Section Names.
Variable L:Lk.
Hypothesis Names:forall i,Good ExportNameValidity.validName(name L i).
Hypothesis Exprs:forall i,Safe(expr L i).
Ltac chain:=repeat first[
 exact I|assumption|split|
 match goal with|-Safe(bind(name L ?i)?f)=>eapply bind_safe_good;[apply Names|intros]end|
 match goal with|-Safe(bind(expr L ?i)?f)=>apply bind_safe;[apply Exprs|intro]end|
 apply bind_safe|intro|
 match goal with|-Safe(if ?x then _ else _)=>destruct x end|
 match goal with|-Safe(match ?x with Some _=>_ |None=>_ end)=>destruct x end].
Lemma type_ctors params allNames allCtors owner names j:
 ExportNameValidity.validName owner->Forall ExportNameValidity.validName names->
 Safe(orderTypeCtors L params allNames allCtors owner names j).
Proof.
 intros Owner Valid;revert j;induction Valid as[|n ns Head Tail IH];intro j;cbn[orderTypeCtors];chain;apply IH.
Qed.
Lemma ordered_ctors params allNames allCtors owners listed:
 Forall ExportNameValidity.validName owners->Forall(Forall ExportNameValidity.validName)listed->
 Safe(orderCtors L params allNames allCtors owners listed).
Proof.
 intros Owners;revert listed;induction Owners as[|owner owners Head Tail IH];intros[|ns listed]Listed;cbn[orderCtors];try exact I.
 inversion Listed;subst.
 apply bind_safe;[apply type_ctors;assumption|intro];apply bind_safe;[apply IH;assumption|intro;exact I].
Qed.
Lemma indices rn owner params indices names types:
 ExportNameValidity.validName rn->ExportNameValidity.validName owner->
 Safe(validateIndices rn owner params indices names types).
Proof.
 intros Rn Owner;revert types;induction names;intros[|t ts];cbn[validateIndices];chain;apply IHnames.
Qed.
Lemma recursor params types ctors expected names signatures r:
 Safe(validateRec L params types ctors expected names signatures r).
Proof.
 unfold validateRec;chain.
 destruct a as[|owner s|owner n];chain.
 apply indices;[assumption|exact(proj1 H)].
Qed.
Local Opaque orderCtors validateRec.
Lemma inductive types ctors recs:Safe(validateInd L types ctors recs).
Proof.
 unfold validateInd;repeat match goal with|-Safe(if ?x then _ else _)=>destruct x;try exact I end.
 eapply bind_safe_good;[apply map_good;intro;apply Names|intros tyNames TyNames].
 apply bind_safe;[apply map_safe;intro;apply Exprs|intro tyTypes].
 eapply bind_safe_good;[apply map_good;intro;apply map_good;apply Names|intros listed Listed].
 apply bind_safe;[apply map_safe;intro;eapply forget;apply Names|intro ctorNames].
 chain.
 - apply ordered_ctors;assumption.
 - apply map_safe;intro;apply recursor.
Qed.
End Names.
End ExportErrorNames.
Print Assumptions ExportErrorNames.inductive.
