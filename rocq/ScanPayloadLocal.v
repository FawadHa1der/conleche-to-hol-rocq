(** Every actual field table and payload branch inherits newline locality.
    Optional fields, duplicate checks and selected parser failures are unchanged. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanLineLocal ScanScalarLocal ScanStringLocal ScanContainerLocal ScanHintsLocal.
Import ListNotations ScanTypes ScanLineLocal.
Unset Implicit Arguments.
Module ScanPayloadLocal.
Theorem str_name:Holds Scan.naiveStrName.
Proof.
 unfold Scan.naiveStrName;apply ScanContainerLocal.object;
 intros key slot selected value;destruct key;cbn[Scan.strNameFields Scan.cvSlots]in selected;try discriminate;
 inversion selected;subst slot;clear selected;apply ScanContainerLocal.slot;
 first[apply ScanScalarLocal.natural|apply ScanScalarLocal.boolean|apply ScanStringLocal.string|apply ScanStringLocal.binder|apply ScanHintsLocal.hints|apply ScanContainerLocal.nat_list].
Qed.
Theorem num_name:Holds Scan.naiveNumName.
Proof.
 unfold Scan.naiveNumName;apply ScanContainerLocal.object;
 intros key slot selected value;destruct key;cbn[Scan.numNameFields Scan.cvSlots]in selected;try discriminate;
 inversion selected;subst slot;clear selected;apply ScanContainerLocal.slot;
 first[apply ScanScalarLocal.natural|apply ScanScalarLocal.boolean|apply ScanStringLocal.string|apply ScanStringLocal.binder|apply ScanHintsLocal.hints|apply ScanContainerLocal.nat_list].
Qed.
Theorem application:Holds Scan.naiveAppExpr.
Proof.
 unfold Scan.naiveAppExpr;apply ScanContainerLocal.object;
 intros key slot selected value;destruct key;cbn[Scan.appFields Scan.cvSlots]in selected;try discriminate;
 inversion selected;subst slot;clear selected;apply ScanContainerLocal.slot;
 first[apply ScanScalarLocal.natural|apply ScanScalarLocal.boolean|apply ScanStringLocal.string|apply ScanStringLocal.binder|apply ScanHintsLocal.hints|apply ScanContainerLocal.nat_list].
Qed.
Theorem lambda:Holds Scan.naiveLamExpr.
Proof.
 unfold Scan.naiveLamExpr;apply ScanContainerLocal.object;
 intros key slot selected value;destruct key;cbn[Scan.binderFields Scan.cvSlots]in selected;try discriminate;
 inversion selected;subst slot;clear selected;apply ScanContainerLocal.slot;
 first[apply ScanScalarLocal.natural|apply ScanScalarLocal.boolean|apply ScanStringLocal.string|apply ScanStringLocal.binder|apply ScanHintsLocal.hints|apply ScanContainerLocal.nat_list].
Qed.
Theorem forall_expr:Holds Scan.naiveForallExpr.
Proof.
 unfold Scan.naiveForallExpr;apply ScanContainerLocal.object;
 intros key slot selected value;destruct key;cbn[Scan.binderFields Scan.cvSlots]in selected;try discriminate;
 inversion selected;subst slot;clear selected;apply ScanContainerLocal.slot;
 first[apply ScanScalarLocal.natural|apply ScanScalarLocal.boolean|apply ScanStringLocal.string|apply ScanStringLocal.binder|apply ScanHintsLocal.hints|apply ScanContainerLocal.nat_list].
Qed.
Theorem let_expr:Holds Scan.naiveLetExpr.
Proof.
 unfold Scan.naiveLetExpr;apply ScanContainerLocal.object;
 intros key slot selected value;destruct key;cbn[Scan.letFields Scan.cvSlots]in selected;try discriminate;
 inversion selected;subst slot;clear selected;apply ScanContainerLocal.slot;
 first[apply ScanScalarLocal.natural|apply ScanScalarLocal.boolean|apply ScanStringLocal.string|apply ScanStringLocal.binder|apply ScanHintsLocal.hints|apply ScanContainerLocal.nat_list].
Qed.
Theorem constant:Holds Scan.naiveConstExpr.
Proof.
 unfold Scan.naiveConstExpr;apply ScanContainerLocal.object;
 intros key slot selected value;destruct key;cbn[Scan.constFields Scan.cvSlots]in selected;try discriminate;
 inversion selected;subst slot;clear selected;apply ScanContainerLocal.slot;
 first[apply ScanScalarLocal.natural|apply ScanScalarLocal.boolean|apply ScanStringLocal.string|apply ScanStringLocal.binder|apply ScanHintsLocal.hints|apply ScanContainerLocal.nat_list].
Qed.
Theorem projection:Holds Scan.naiveProjExpr.
Proof.
 unfold Scan.naiveProjExpr;apply ScanContainerLocal.object;
 intros key slot selected value;destruct key;cbn[Scan.projFields Scan.cvSlots]in selected;try discriminate;
 inversion selected;subst slot;clear selected;apply ScanContainerLocal.slot;
 first[apply ScanScalarLocal.natural|apply ScanScalarLocal.boolean|apply ScanStringLocal.string|apply ScanStringLocal.binder|apply ScanHintsLocal.hints|apply ScanContainerLocal.nat_list].
Qed.
Theorem rule:Holds Scan.naiveRule.
Proof.
 unfold Scan.naiveRule;apply ScanContainerLocal.object;
 intros key slot selected value;destruct key;cbn[Scan.ruleFields Scan.cvSlots]in selected;try discriminate;
 inversion selected;subst slot;clear selected;apply ScanContainerLocal.slot;
 first[apply ScanScalarLocal.natural|apply ScanScalarLocal.boolean|apply ScanStringLocal.string|apply ScanStringLocal.binder|apply ScanHintsLocal.hints|apply ScanContainerLocal.nat_list].
Qed.
Theorem rules:Holds Scan.naiveRules.
Proof. apply ScanContainerLocal.list;[reflexivity|apply rule]. Qed.
Theorem recursor:Holds Scan.naiveIndRec.
Proof.
 unfold Scan.naiveIndRec;apply ScanContainerLocal.object;
 intros key slot selected value;destruct key;cbn[Scan.indRecFields Scan.cvSlots]in selected;try discriminate;
 inversion selected;subst slot;clear selected;apply ScanContainerLocal.slot;
 first[apply ScanScalarLocal.natural|apply ScanScalarLocal.boolean|apply ScanStringLocal.string|apply ScanStringLocal.binder|apply ScanHintsLocal.hints|apply ScanContainerLocal.nat_list|apply rules].
Qed.
Theorem recursors:Holds Scan.naiveIndRecs.
Proof. apply ScanContainerLocal.list;[reflexivity|apply recursor]. Qed.
Theorem ind_type:Holds Scan.naiveIndType.
Proof.
 unfold Scan.naiveIndType;apply ScanContainerLocal.object;
 intros key slot selected value;destruct key;cbn[Scan.indTypeFields Scan.cvSlots]in selected;try discriminate;
 inversion selected;subst slot;clear selected;apply ScanContainerLocal.slot;
 first[apply ScanScalarLocal.natural|apply ScanScalarLocal.boolean|apply ScanStringLocal.string|apply ScanStringLocal.binder|apply ScanHintsLocal.hints|apply ScanContainerLocal.nat_list|apply rules|apply recursors].
Qed.
Theorem ind_types:Holds Scan.naiveIndTypes.
Proof. apply ScanContainerLocal.list;[reflexivity|apply ind_type]. Qed.
Theorem constructor:Holds Scan.naiveIndCtor.
Proof.
 unfold Scan.naiveIndCtor;apply ScanContainerLocal.object;
 intros key slot selected value;destruct key;cbn[Scan.indCtorFields Scan.cvSlots]in selected;try discriminate;
 inversion selected;subst slot;clear selected;apply ScanContainerLocal.slot;
 first[apply ScanScalarLocal.natural|apply ScanScalarLocal.boolean|apply ScanStringLocal.string|apply ScanStringLocal.binder|apply ScanHintsLocal.hints|apply ScanContainerLocal.nat_list|apply rules|apply recursors|apply ind_types].
Qed.
Theorem constructors:Holds Scan.naiveIndCtors.
Proof. apply ScanContainerLocal.list;[reflexivity|apply constructor]. Qed.
Theorem axiom:Holds Scan.naiveAxiomDecl.
Proof.
 unfold Scan.naiveAxiomDecl;apply ScanContainerLocal.object;
 intros key slot selected value;destruct key;cbn[Scan.axiomFields Scan.cvSlots]in selected;try discriminate;
 inversion selected;subst slot;clear selected;apply ScanContainerLocal.slot;
 first[apply ScanScalarLocal.natural|apply ScanScalarLocal.boolean|apply ScanStringLocal.string|apply ScanStringLocal.binder|apply ScanHintsLocal.hints|apply ScanContainerLocal.nat_list|apply rules|apply recursors|apply ind_types|apply constructors].
Qed.
Theorem definition:Holds Scan.naiveDefDecl.
Proof.
 unfold Scan.naiveDefDecl;apply ScanContainerLocal.object;
 intros key slot selected value;destruct key;cbn[Scan.defFields Scan.cvSlots]in selected;try discriminate;
 inversion selected;subst slot;clear selected;apply ScanContainerLocal.slot;
 first[apply ScanScalarLocal.natural|apply ScanScalarLocal.boolean|apply ScanStringLocal.string|apply ScanStringLocal.binder|apply ScanHintsLocal.hints|apply ScanContainerLocal.nat_list|apply rules|apply recursors|apply ind_types|apply constructors].
Qed.
Theorem theorem_decl:Holds Scan.naiveThmDecl.
Proof.
 unfold Scan.naiveThmDecl;apply ScanContainerLocal.object;
 intros key slot selected value;destruct key;cbn[Scan.thmFields Scan.cvSlots]in selected;try discriminate;
 inversion selected;subst slot;clear selected;apply ScanContainerLocal.slot;
 first[apply ScanScalarLocal.natural|apply ScanScalarLocal.boolean|apply ScanStringLocal.string|apply ScanStringLocal.binder|apply ScanHintsLocal.hints|apply ScanContainerLocal.nat_list|apply rules|apply recursors|apply ind_types|apply constructors].
Qed.
Theorem opaque:Holds Scan.naiveOpaqueDecl.
Proof.
 unfold Scan.naiveOpaqueDecl;apply ScanContainerLocal.object;
 intros key slot selected value;destruct key;cbn[Scan.opaqueFields Scan.cvSlots]in selected;try discriminate;
 inversion selected;subst slot;clear selected;apply ScanContainerLocal.slot;
 first[apply ScanScalarLocal.natural|apply ScanScalarLocal.boolean|apply ScanStringLocal.string|apply ScanStringLocal.binder|apply ScanHintsLocal.hints|apply ScanContainerLocal.nat_list|apply rules|apply recursors|apply ind_types|apply constructors].
Qed.
Theorem quotient:Holds Scan.naiveQuotDecl.
Proof.
 unfold Scan.naiveQuotDecl;apply ScanContainerLocal.object;
 intros key slot selected value;destruct key;cbn[Scan.quotFields Scan.cvSlots]in selected;try discriminate;
 inversion selected;subst slot;clear selected;apply ScanContainerLocal.slot;
 first[apply ScanScalarLocal.natural|apply ScanScalarLocal.boolean|apply ScanStringLocal.string|apply ScanStringLocal.binder|apply ScanHintsLocal.hints|apply ScanContainerLocal.nat_list|apply rules|apply recursors|apply ind_types|apply constructors].
Qed.
Theorem inductive:Holds Scan.naiveIndDecl.
Proof.
 unfold Scan.naiveIndDecl;apply ScanContainerLocal.object;
 intros key slot selected value;destruct key;cbn[Scan.indFields Scan.cvSlots]in selected;try discriminate;
 inversion selected;subst slot;clear selected;apply ScanContainerLocal.slot;
 first[apply ScanScalarLocal.natural|apply ScanScalarLocal.boolean|apply ScanStringLocal.string|apply ScanStringLocal.binder|apply ScanHintsLocal.hints|apply ScanContainerLocal.nat_list|apply rules|apply recursors|apply ind_types|apply constructors].
Qed.
Theorem level_pair:forall imax,Holds(Scan.naiveLevelPair imax).
Proof.
 intros imax l none;destruct(ScanContainerLocal.nat_list l none)as[[values rest|tag rest][suffix same]].
 - destruct values as[|a[|b[|extra values]]].
   all:try(exists(err expectedList l);split;[apply suffix_refl|intro x;unfold Scan.naiveLevelPair;rewrite same;reflexivity]).
   exists(ok(LPLevel(if imax then LRIMax a b else LRMax a b))rest);split;[exact suffix|intro x;unfold Scan.naiveLevelPair;rewrite same;reflexivity].
 - exists(err tag rest);split;[exact suffix|intro x;unfold Scan.naiveLevelPair;rewrite same;reflexivity].
Qed.
Lemma header_cons:forall c rest,Scan.naiveHeader(c::rest)=if c=?123 then
 match Scan.naiveSkipBraced rest 0 with Some tail=>ok LPHeader tail|None=>err expectedObject(c::rest)end
 else err expectedObject(c::rest).
Proof. intros c rest;do 123(destruct c as[|c];[reflexivity|]);destruct c;reflexivity. Qed.
Theorem header:Holds Scan.naiveHeader.
Proof.
 intros l none;destruct l as[|c l].
 - exists(err expectedObject[]);split;[apply suffix_refl|reflexivity].
 - destruct(c=?123)eqn:open.
   + destruct(ScanContainerLocal.braced 0 l(no_newline_tail c l none))as[[value rest|tag rest][suffix same]].
     * exists(ok LPHeader rest);split;[eapply suffix_trans;[exact suffix|apply suffix_cons]|].
       intro x;cbn[app];rewrite header_cons,open;unfold Scan.naiveSkipBraced;rewrite same;reflexivity.
     * exists(err expectedObject(c::l));split;[apply suffix_refl|].
       intro x;cbn[app];rewrite header_cons,open;unfold Scan.naiveSkipBraced;rewrite same;reflexivity.
   + exists(err expectedObject(c::l));split;[apply suffix_refl|intro x;cbn[app];rewrite header_cons,open;reflexivity].
Qed.
Theorem payload:forall key parse,Scan.payloadParser key=Some parse->Holds parse.
Proof.
 intros key;destruct key;cbn[Scan.payloadParser];intros parse selected;try discriminate;
 inversion selected;subst parse;clear selected;
 try apply mapped;
 first[apply ScanScalarLocal.natural|apply level_pair|apply str_name|apply num_name|
 apply application|apply lambda|apply forall_expr|apply let_expr|apply constant|apply projection|
 apply ScanStringLocal.quoted|apply ScanStringLocal.string|apply axiom|apply definition|
 apply theorem_decl|apply opaque|apply quotient|apply inductive|apply header].
Qed.
End ScanPayloadLocal.
Print Assumptions ScanPayloadLocal.payload.
