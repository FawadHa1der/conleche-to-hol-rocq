(** Data invariants for every value embedded in concrete frontend diagnostics. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax Frontend ScanTypes Scan ExportC ExportNameValidity.
Import ListNotations ScanTypes ExportC.
Unset Implicit Arguments.
Module ExportErrorData.
Definition invalid reason:Prop:=match reason with
 |DuplicateConstructor|ConstructorCount _ _=>True
 |MissingConstructor n|ConstructorFields n _ _ _|RecursorParameters n _ _
 |RecursorMotives n _ _|RecursorMinors n _ _|RecursorK n _ _=>ExportNameValidity.validName n
 |ConstructorIndex n owner _ _|RecursorIndices n owner _ _ _=>
   ExportNameValidity.validName n /\ ExportNameValidity.validName owner
 |ConstructorOwner n actual expected=>ExportNameValidity.validName n /\
   ExportNameValidity.validName actual /\ ExportNameValidity.validName expected end.
Definition parse reason:Prop:=match reason with
 |Undefined _ _|Rebound _ _=>True
 |UnknownQuotient bytes=>Scan.validUTF8 bytes=true|InvalidStringLiteral=>False end.
Definition declined reason:Prop:=match reason with
 |DefinitionSafety bytes=>Scan.validUTF8 bytes=true|_=>True end.
Definition Valid reason:Prop:=match reason with
 |ParseFailure p=>parse p|Invalid p=>invalid p|Declined p=>declined p|ScanFailure _ _=>False end.
Definition Good{A}(P:A->Prop)(result:Result A):Prop:=match result with inl reason=>Valid reason|inr value=>P value end.
Definition Safe{A}(result:Result A):Prop:=Good(fun _=>True)result.
Lemma forget A(P:A->Prop)r:Good P r->Safe r.
Proof. destruct r;cbn[Good Safe];auto. Qed.
Lemma bind_good A B(P:A->Prop)(Q:B->Prop)(r:Result A)(f:A->Result B):
 Good P r->(forall a,P a->Good Q(f a))->Good Q(bind r f).
Proof. destruct r;cbn[Good bind];auto. Qed.
Lemma bind_safe_good A B(P:A->Prop)(r:Result A)(f:A->Result B):
 Good P r->(forall a,P a->Safe(f a))->Safe(bind r f).
Proof. apply bind_good. Qed.
Lemma bind_safe A B(r:Result A)(f:A->Result B):Safe r->(forall a,Safe(f a))->Safe(bind r f).
Proof. destruct r;cbn[Safe Good bind];auto. Qed.
Lemma map_good A B(Q:B->Prop)(f:A->Result B)xs:
 (forall a,Good Q(f a))->Good(Forall Q)(mapM f xs).
Proof.
 intro H;induction xs as[|a xs IH];cbn[mapM];[constructor|].
 eapply bind_good;[apply H|intros b Bv].
 eapply bind_good;[exact IH|intros bs Bsv];constructor;assumption.
Qed.
Lemma map_safe A B(f:A->Result B)xs:(forall a,Safe(f a))->Safe(mapM f xs).
Proof. intro H;eapply forget;apply map_good;exact H. Qed.
Lemma lookup_safe A kind(t:list(nat*A))i:Safe(lookup kind t i).
Proof. unfold lookup;destruct(table_get t i);exact I. Qed.
Lemma fresh_safe A kind(t:list(nat*A))i:Safe(fresh kind t i).
Proof. unfold fresh;destruct(table_bound t i);exact I. Qed.
Lemma lookup_name st i:ExportNameValidity.validState st->
 Good ExportNameValidity.validName(name(stateLk st)i).
Proof.
 intro State;change(Good ExportNameValidity.validName(lookup Names(st_names st)i));unfold lookup.
 destruct(table_get(st_names st)i)eqn:Found;[|exact I].
 eapply ExportNameValidity.lookup_valid;[exact State|exact Found].
Qed.
End ExportErrorData.
