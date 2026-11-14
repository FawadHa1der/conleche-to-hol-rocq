(** Actual reconstruction establishes validity of every diagnostic payload. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax Frontend ScanTypes Scan ExportC ScanStringValidity ScanDisplayStrings ScanAllStringValidity ExportNameValidity ExportErrorData ExportErrorNames.
Import ListNotations ScanTypes ExportC ExportErrorData.
Unset Implicit Arguments.
Module ExportErrorReconstruction.
Section Reconstruction.
Variable L:Lk.
Hypothesis Names:forall i,Good ExportNameValidity.validName(name L i).
Hypothesis Levels:forall i,Safe(level L i).
Hypothesis Exprs:forall i,Safe(expr L i).
Lemma names_safe i:Safe(name L i).
Proof. eapply forget;apply Names. Qed.
Ltac chain:=repeat first[
 exact I|assumption|apply names_safe|apply Levels|apply Exprs|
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
Local Opaque cvOf ruleOf.
Lemma block_safe types ctors recs params:Safe(indBlockOf L types ctors recs params).
Proof. unfold indBlockOf;repeat first[progress chain|apply cv_safe|apply rule_safe]. Qed.
Local Opaque indBlockOf validateInd.
Lemma declaration_safe d:ScanDisplayStrings.declaration d->Safe(declOf L d).
Proof.
 destruct d;intro Valid;cbn[declOf];repeat first[
 progress chain|apply cv_safe|apply block_safe|apply ExportErrorNames.inductive;assumption].
Qed.
End Reconstruction.
Local Opaque nameOf levelOf exprOf declOf.
Theorem apply_line st record:ExportNameValidity.validState st->ScanAllStringValidity.record record->
 Safe(applyLine st record).
Proof.
 intros State Record.
 assert(Names:forall i,Good ExportNameValidity.validName(name(stateLk st)i))by(intro;apply lookup_name;assumption).
 assert(Levels:forall i,Safe(level(stateLk st)i))by(intro;apply lookup_safe).
 assert(Exprs:forall i,Safe(expr(stateLk st)i))by(intro;apply lookup_safe).
 destruct record;cbn[applyLine];repeat first[
 exact I|assumption|apply bind_safe|intro|apply fresh_safe|
 apply name_safe|apply level_safe|apply expression_safe|apply declaration_safe].
Qed.
End ExportErrorReconstruction.
Print Assumptions ExportErrorReconstruction.apply_line.
