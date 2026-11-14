(** Actual reconstruction never invents scanner errors or the port-only
    invalid-string case once parsed literal validity has been established. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax Frontend ScanTypes Scan ExportC ScanStringValidity ScanAllStringValidity.
Import ListNotations ScanTypes ExportC.
Unset Implicit Arguments.
Module ExportReconstructionErrors.
Definition Allowed e:=match e with
 |ParseFailure InvalidStringLiteral|ScanFailure _ _=>False|_=>True end.
Definition Safe{A}(r:Result A):Prop:=match r with inl e=>Allowed e|inr _=>True end.
Lemma bind_safe{A B}(r:Result A)(f:A->Result B):Safe r->(forall a,Safe(f a))->Safe(bind r f).
Proof. destruct r;cbn[Safe bind];auto. Qed.
Lemma map_safe{A B}(f:A->Result B)xs:(forall a,Safe(f a))->Safe(mapM f xs).
Proof. intro H;induction xs;cbn[mapM];[exact I|];apply bind_safe;[apply H|intro;apply bind_safe;[assumption|intro;exact I]]. Qed.
Lemma lookup_safe{A}kind(t:list(nat*A))i:Safe(lookup kind t i).
Proof. unfold lookup;destruct(table_get t i);exact I. Qed.
Lemma fresh_safe{A}kind(t:list(nat*A))i:Safe(fresh kind t i).
Proof. unfold fresh;destruct(table_bound t i);exact I. Qed.
Definition LkSafe L:=(forall i,Safe(name L i))/\(forall i,Safe(level L i))/\(forall i,Safe(expr L i)).
Lemma state_safe st:LkSafe(stateLk st).
Proof. split;[intro;apply lookup_safe|split;intro;apply lookup_safe]. Qed.

Section Reconstruction.
Variable L:Lk.
Hypothesis Names:forall i,Safe(name L i).
Hypothesis Levels:forall i,Safe(level L i).
Hypothesis Exprs:forall i,Safe(expr L i).
Ltac chain := repeat first[
 exact I|assumption|apply Names|apply Levels|apply Exprs|
 apply bind_safe|apply map_safe|intro|
 match goal with|-Safe(if ?x then _ else _)=>destruct x end|
 match goal with|-Safe(match ?x with Some _=>_ |None=>_ end)=>destruct x end].
Lemma name_safe r:Safe(nameOf L r).
Proof. destruct r;cbn[nameOf];chain. Qed.
Lemma level_safe r:Safe(levelOf L r).
Proof. destruct r;cbn[levelOf];chain. Qed.
Lemma expression_safe r:ScanStringValidity.expression r->Safe(exprOf L r).
Proof.
 destruct r;intro Valid;cbn[exprOf];try solve[chain].
 cbn[ScanStringValidity.expression]in Valid;unfold Scan.validUTF8 in Valid.
 destruct(Scan.decodeUTF8 s);[exact I|discriminate].
Qed.
Lemma cv_safe r:Safe(cvOf L r).
Proof. unfold cvOf;chain. Qed.
Lemma rule_safe r:Safe(ruleOf L r).
Proof. unfold ruleOf;chain. Qed.
Lemma type_ctors_safe params allNames allCtors owner names j:
 Safe(orderTypeCtors L params allNames allCtors owner names j).
Proof.
 revert j;induction names as[|n ns IH];intro j;cbn[orderTypeCtors];chain;apply IH.
Qed.
Lemma ctors_safe params allNames allCtors owners listed:
 Safe(orderCtors L params allNames allCtors owners listed).
Proof.
 revert listed;induction owners;intros[|ns listed];cbn[orderCtors];try exact I.
 apply bind_safe;[apply type_ctors_safe|intro;apply bind_safe;[apply IHowners|intro;exact I]].
Qed.
Lemma indices_safe rn owner params indices names types:
 Safe(validateIndices rn owner params indices names types).
Proof.
 revert types;induction names;intros[|t ts];cbn[validateIndices];chain;apply IHnames.
Qed.
Lemma rec_safe params types ctors expected names signatures r:
 Safe(validateRec L params types ctors expected names signatures r).
Proof.
 unfold validateRec;chain.
 destruct a;chain;apply indices_safe.
Qed.
Local Opaque orderCtors validateRec cvOf ruleOf.
Lemma ind_safe types ctors recs:Safe(validateInd L types ctors recs).
Proof.
 unfold validateInd;chain.
 - apply ctors_safe.
 - apply rec_safe.
Qed.
Local Opaque validateInd.
Lemma block_safe types ctors recs params:Safe(indBlockOf L types ctors recs params).
Proof.
 unfold indBlockOf;repeat first[progress chain|apply cv_safe|apply rule_safe].
Qed.
Local Opaque indBlockOf.
Lemma declaration_safe d:Safe(declOf L d).
Proof.
 destruct d;cbn[declOf];repeat first[progress chain|apply cv_safe|apply ind_safe|apply block_safe].
Qed.
End Reconstruction.
Local Opaque nameOf levelOf exprOf declOf.

Theorem apply_line st record:ScanAllStringValidity.record record->Safe(applyLine st record).
Proof.
 intros Valid;destruct(state_safe st)as[Names[Levels Exprs]].
 destruct record;cbn[applyLine];repeat first[
 exact I|apply Names|apply Levels|apply Exprs|apply bind_safe|intro|apply fresh_safe|
 apply name_safe|apply level_safe|apply expression_safe|apply declaration_safe|assumption].
Qed.
End ExportReconstructionErrors.
Print Assumptions ExportReconstructionErrors.apply_line.
