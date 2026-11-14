(** All concrete object fields discharge the generic forward cursor bounds.
    No callback bound remains at the final payload classifier. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursorResult ScanCursorObject ScanCursorList
 ScanCursorBounds ScanContainerBounds ScanSpecialBounds
 ScanCursorStrName ScanCursorAppExpr ScanCursorLamExpr ScanCursorForallExpr ScanCursorLetExpr ScanCursorConstExpr ScanCursorProjExpr ScanCursorRule ScanCursorIndType ScanCursorIndCtor ScanCursorIndRec ScanCursorAxiomDecl ScanCursorDefDecl ScanCursorThmDecl ScanCursorOpaqueDecl ScanCursorQuotDecl ScanCursorIndDecl ScanCursorRuleList ScanCursorIndTypeList ScanCursorIndCtorList ScanCursorIndRecList.
Import ListNotations ScanTypes ScanCursorResult ScanCursorBounds.
Unset Implicit Arguments.
Module ScanObjectBounds.
Theorem strname:Reader ScanCursorStrName.scanStrName.
Proof.
 intros b i Inside;rewrite ScanCursorStrName.generic;apply mapped;apply ScanContainerBounds.object.
 - intros key field Selected xs p state InRange;destruct key;
   cbn[ScanCursorStrName.fields]in Selected;try discriminate;inversion Selected;subst field.
   all: first[apply ScanContainerBounds.slot|apply ScanContainerBounds.slot_drop];
   [first[apply ScanCursorBounds.natural|apply ScanCursorBounds.boolean|apply ScanCursorBounds.nat_list|apply ScanCursorBounds.string|apply ScanCursorBounds.quoted_nat|apply ScanCursorBounds.binder|apply ScanSpecialBounds.hints]|exact InRange].
 - exact Inside.
Qed.
Theorem appexpr:Reader ScanCursorAppExpr.scanAppExpr.
Proof.
 intros b i Inside;rewrite ScanCursorAppExpr.generic;apply mapped;apply ScanContainerBounds.object.
 - intros key field Selected xs p state InRange;destruct key;
   cbn[ScanCursorAppExpr.fields]in Selected;try discriminate;inversion Selected;subst field.
   all: first[apply ScanContainerBounds.slot|apply ScanContainerBounds.slot_drop];
   [first[apply ScanCursorBounds.natural|apply ScanCursorBounds.boolean|apply ScanCursorBounds.nat_list|apply ScanCursorBounds.string|apply ScanCursorBounds.quoted_nat|apply ScanCursorBounds.binder|apply ScanSpecialBounds.hints|apply strname]|exact InRange].
 - exact Inside.
Qed.
Theorem lamexpr:Reader ScanCursorLamExpr.scanLamExpr.
Proof.
 intros b i Inside;rewrite ScanCursorLamExpr.generic;apply mapped;apply ScanContainerBounds.object.
 - intros key field Selected xs p state InRange;destruct key;
   cbn[ScanCursorLamExpr.fields]in Selected;try discriminate;inversion Selected;subst field.
   all: first[apply ScanContainerBounds.slot|apply ScanContainerBounds.slot_drop];
   [first[apply ScanCursorBounds.natural|apply ScanCursorBounds.boolean|apply ScanCursorBounds.nat_list|apply ScanCursorBounds.string|apply ScanCursorBounds.quoted_nat|apply ScanCursorBounds.binder|apply ScanSpecialBounds.hints|apply strname|apply appexpr]|exact InRange].
 - exact Inside.
Qed.
Theorem forallexpr:Reader ScanCursorForallExpr.scanForallExpr.
Proof.
 intros b i Inside;rewrite ScanCursorForallExpr.generic;apply mapped;apply ScanContainerBounds.object.
 - intros key field Selected xs p state InRange;destruct key;
   cbn[ScanCursorForallExpr.fields]in Selected;try discriminate;inversion Selected;subst field.
   all: first[apply ScanContainerBounds.slot|apply ScanContainerBounds.slot_drop];
   [first[apply ScanCursorBounds.natural|apply ScanCursorBounds.boolean|apply ScanCursorBounds.nat_list|apply ScanCursorBounds.string|apply ScanCursorBounds.quoted_nat|apply ScanCursorBounds.binder|apply ScanSpecialBounds.hints|apply strname|apply appexpr|apply lamexpr]|exact InRange].
 - exact Inside.
Qed.
Theorem letexpr:Reader ScanCursorLetExpr.scanLetExpr.
Proof.
 intros b i Inside;rewrite ScanCursorLetExpr.generic;apply mapped;apply ScanContainerBounds.object.
 - intros key field Selected xs p state InRange;destruct key;
   cbn[ScanCursorLetExpr.fields]in Selected;try discriminate;inversion Selected;subst field.
   all: first[apply ScanContainerBounds.slot|apply ScanContainerBounds.slot_drop];
   [first[apply ScanCursorBounds.natural|apply ScanCursorBounds.boolean|apply ScanCursorBounds.nat_list|apply ScanCursorBounds.string|apply ScanCursorBounds.quoted_nat|apply ScanCursorBounds.binder|apply ScanSpecialBounds.hints|apply strname|apply appexpr|apply lamexpr|apply forallexpr]|exact InRange].
 - exact Inside.
Qed.
Theorem constexpr:Reader ScanCursorConstExpr.scanConstExpr.
Proof.
 intros b i Inside;rewrite ScanCursorConstExpr.generic;apply mapped;apply ScanContainerBounds.object.
 - intros key field Selected xs p state InRange;destruct key;
   cbn[ScanCursorConstExpr.fields]in Selected;try discriminate;inversion Selected;subst field.
   all: first[apply ScanContainerBounds.slot|apply ScanContainerBounds.slot_drop];
   [first[apply ScanCursorBounds.natural|apply ScanCursorBounds.boolean|apply ScanCursorBounds.nat_list|apply ScanCursorBounds.string|apply ScanCursorBounds.quoted_nat|apply ScanCursorBounds.binder|apply ScanSpecialBounds.hints|apply strname|apply appexpr|apply lamexpr|apply forallexpr|apply letexpr]|exact InRange].
 - exact Inside.
Qed.
Theorem projexpr:Reader ScanCursorProjExpr.scanProjExpr.
Proof.
 intros b i Inside;rewrite ScanCursorProjExpr.generic;apply mapped;apply ScanContainerBounds.object.
 - intros key field Selected xs p state InRange;destruct key;
   cbn[ScanCursorProjExpr.fields]in Selected;try discriminate;inversion Selected;subst field.
   all: first[apply ScanContainerBounds.slot|apply ScanContainerBounds.slot_drop];
   [first[apply ScanCursorBounds.natural|apply ScanCursorBounds.boolean|apply ScanCursorBounds.nat_list|apply ScanCursorBounds.string|apply ScanCursorBounds.quoted_nat|apply ScanCursorBounds.binder|apply ScanSpecialBounds.hints|apply strname|apply appexpr|apply lamexpr|apply forallexpr|apply letexpr|apply constexpr]|exact InRange].
 - exact Inside.
Qed.
Theorem rule:Reader ScanCursorRule.scanRule.
Proof.
 intros b i Inside;rewrite ScanCursorRule.generic;apply mapped;apply ScanContainerBounds.object.
 - intros key field Selected xs p state InRange;destruct key;
   cbn[ScanCursorRule.fields]in Selected;try discriminate;inversion Selected;subst field.
   all: first[apply ScanContainerBounds.slot|apply ScanContainerBounds.slot_drop];
   [first[apply ScanCursorBounds.natural|apply ScanCursorBounds.boolean|apply ScanCursorBounds.nat_list|apply ScanCursorBounds.string|apply ScanCursorBounds.quoted_nat|apply ScanCursorBounds.binder|apply ScanSpecialBounds.hints|apply strname|apply appexpr|apply lamexpr|apply forallexpr|apply letexpr|apply constexpr|apply projexpr]|exact InRange].
 - exact Inside.
Qed.
Theorem indtype:Reader ScanCursorIndType.scanIndType.
Proof.
 intros b i Inside;rewrite ScanCursorIndType.generic;apply mapped;apply ScanContainerBounds.object.
 - intros key field Selected xs p state InRange;destruct key;
   cbn[ScanCursorIndType.fields]in Selected;try discriminate;inversion Selected;subst field.
   all: first[apply ScanContainerBounds.slot|apply ScanContainerBounds.slot_drop];
   [first[apply ScanCursorBounds.natural|apply ScanCursorBounds.boolean|apply ScanCursorBounds.nat_list|apply ScanCursorBounds.string|apply ScanCursorBounds.quoted_nat|apply ScanCursorBounds.binder|apply ScanSpecialBounds.hints|apply strname|apply appexpr|apply lamexpr|apply forallexpr|apply letexpr|apply constexpr|apply projexpr|apply rule]|exact InRange].
 - exact Inside.
Qed.
Theorem indctor:Reader ScanCursorIndCtor.scanIndCtor.
Proof.
 intros b i Inside;rewrite ScanCursorIndCtor.generic;apply mapped;apply ScanContainerBounds.object.
 - intros key field Selected xs p state InRange;destruct key;
   cbn[ScanCursorIndCtor.fields]in Selected;try discriminate;inversion Selected;subst field.
   all: first[apply ScanContainerBounds.slot|apply ScanContainerBounds.slot_drop];
   [first[apply ScanCursorBounds.natural|apply ScanCursorBounds.boolean|apply ScanCursorBounds.nat_list|apply ScanCursorBounds.string|apply ScanCursorBounds.quoted_nat|apply ScanCursorBounds.binder|apply ScanSpecialBounds.hints|apply strname|apply appexpr|apply lamexpr|apply forallexpr|apply letexpr|apply constexpr|apply projexpr|apply rule|apply indtype]|exact InRange].
 - exact Inside.
Qed.
Theorem rules:Reader ScanCursorRuleList.scanRules.
Proof.
 intros b i Inside;unfold ScanCursorRuleList.scanRules,ScanCursorRuleList.scanRuleListLoop;rewrite ScanCursorRuleList.loop_spec.
 change(Bounds b i(ScanCursorList.scanList(Nat.eqb 123)ScanCursorRule.scanRule b i)).
 apply ScanContainerBounds.list_reader;[apply rule|exact Inside].
Qed.
Theorem indrec:Reader ScanCursorIndRec.scanIndRec.
Proof.
 intros b i Inside;rewrite ScanCursorIndRec.generic;apply mapped;apply ScanContainerBounds.object.
 - intros key field Selected xs p state InRange;destruct key;
   cbn[ScanCursorIndRec.fields]in Selected;try discriminate;inversion Selected;subst field.
   all: first[apply ScanContainerBounds.slot|apply ScanContainerBounds.slot_drop];
   [first[apply ScanCursorBounds.natural|apply ScanCursorBounds.boolean|apply ScanCursorBounds.nat_list|apply ScanCursorBounds.string|apply ScanCursorBounds.quoted_nat|apply ScanCursorBounds.binder|apply ScanSpecialBounds.hints|apply strname|apply appexpr|apply lamexpr|apply forallexpr|apply letexpr|apply constexpr|apply projexpr|apply rule|apply indtype|apply indctor|apply rules]|exact InRange].
 - exact Inside.
Qed.
Theorem axiomdecl:Reader ScanCursorAxiomDecl.scanAxiomDecl.
Proof.
 intros b i Inside;rewrite ScanCursorAxiomDecl.generic;apply mapped;apply ScanContainerBounds.object.
 - intros key field Selected xs p state InRange;destruct key;
   cbn[ScanCursorAxiomDecl.fields]in Selected;try discriminate;inversion Selected;subst field.
   all: first[apply ScanContainerBounds.slot|apply ScanContainerBounds.slot_drop];
   [first[apply ScanCursorBounds.natural|apply ScanCursorBounds.boolean|apply ScanCursorBounds.nat_list|apply ScanCursorBounds.string|apply ScanCursorBounds.quoted_nat|apply ScanCursorBounds.binder|apply ScanSpecialBounds.hints|apply strname|apply appexpr|apply lamexpr|apply forallexpr|apply letexpr|apply constexpr|apply projexpr|apply rule|apply indtype|apply indctor|apply rules|apply indrec]|exact InRange].
 - exact Inside.
Qed.
Theorem defdecl:Reader ScanCursorDefDecl.scanDefDecl.
Proof.
 intros b i Inside;rewrite ScanCursorDefDecl.generic;apply mapped;apply ScanContainerBounds.object.
 - intros key field Selected xs p state InRange;destruct key;
   cbn[ScanCursorDefDecl.fields]in Selected;try discriminate;inversion Selected;subst field.
   all: first[apply ScanContainerBounds.slot|apply ScanContainerBounds.slot_drop];
   [first[apply ScanCursorBounds.natural|apply ScanCursorBounds.boolean|apply ScanCursorBounds.nat_list|apply ScanCursorBounds.string|apply ScanCursorBounds.quoted_nat|apply ScanCursorBounds.binder|apply ScanSpecialBounds.hints|apply strname|apply appexpr|apply lamexpr|apply forallexpr|apply letexpr|apply constexpr|apply projexpr|apply rule|apply indtype|apply indctor|apply rules|apply indrec|apply axiomdecl]|exact InRange].
 - exact Inside.
Qed.
Theorem thmdecl:Reader ScanCursorThmDecl.scanThmDecl.
Proof.
 intros b i Inside;rewrite ScanCursorThmDecl.generic;apply mapped;apply ScanContainerBounds.object.
 - intros key field Selected xs p state InRange;destruct key;
   cbn[ScanCursorThmDecl.fields]in Selected;try discriminate;inversion Selected;subst field.
   all: first[apply ScanContainerBounds.slot|apply ScanContainerBounds.slot_drop];
   [first[apply ScanCursorBounds.natural|apply ScanCursorBounds.boolean|apply ScanCursorBounds.nat_list|apply ScanCursorBounds.string|apply ScanCursorBounds.quoted_nat|apply ScanCursorBounds.binder|apply ScanSpecialBounds.hints|apply strname|apply appexpr|apply lamexpr|apply forallexpr|apply letexpr|apply constexpr|apply projexpr|apply rule|apply indtype|apply indctor|apply rules|apply indrec|apply axiomdecl|apply defdecl]|exact InRange].
 - exact Inside.
Qed.
Theorem opaquedecl:Reader ScanCursorOpaqueDecl.scanOpaqueDecl.
Proof.
 intros b i Inside;rewrite ScanCursorOpaqueDecl.generic;apply mapped;apply ScanContainerBounds.object.
 - intros key field Selected xs p state InRange;destruct key;
   cbn[ScanCursorOpaqueDecl.fields]in Selected;try discriminate;inversion Selected;subst field.
   all: first[apply ScanContainerBounds.slot|apply ScanContainerBounds.slot_drop];
   [first[apply ScanCursorBounds.natural|apply ScanCursorBounds.boolean|apply ScanCursorBounds.nat_list|apply ScanCursorBounds.string|apply ScanCursorBounds.quoted_nat|apply ScanCursorBounds.binder|apply ScanSpecialBounds.hints|apply strname|apply appexpr|apply lamexpr|apply forallexpr|apply letexpr|apply constexpr|apply projexpr|apply rule|apply indtype|apply indctor|apply rules|apply indrec|apply axiomdecl|apply defdecl|apply thmdecl]|exact InRange].
 - exact Inside.
Qed.
Theorem quotdecl:Reader ScanCursorQuotDecl.scanQuotDecl.
Proof.
 intros b i Inside;rewrite ScanCursorQuotDecl.generic;apply mapped;apply ScanContainerBounds.object.
 - intros key field Selected xs p state InRange;destruct key;
   cbn[ScanCursorQuotDecl.fields]in Selected;try discriminate;inversion Selected;subst field.
   all: first[apply ScanContainerBounds.slot|apply ScanContainerBounds.slot_drop];
   [first[apply ScanCursorBounds.natural|apply ScanCursorBounds.boolean|apply ScanCursorBounds.nat_list|apply ScanCursorBounds.string|apply ScanCursorBounds.quoted_nat|apply ScanCursorBounds.binder|apply ScanSpecialBounds.hints|apply strname|apply appexpr|apply lamexpr|apply forallexpr|apply letexpr|apply constexpr|apply projexpr|apply rule|apply indtype|apply indctor|apply rules|apply indrec|apply axiomdecl|apply defdecl|apply thmdecl|apply opaquedecl]|exact InRange].
 - exact Inside.
Qed.
Theorem indtypes:Reader ScanCursorIndTypeList.scanIndTypes.
Proof.
 intros b i Inside;unfold ScanCursorIndTypeList.scanIndTypes,ScanCursorIndTypeList.scanIndTypeListLoop;rewrite ScanCursorIndTypeList.loop_spec.
 change(Bounds b i(ScanCursorList.scanList(Nat.eqb 123)ScanCursorIndType.scanIndType b i)).
 apply ScanContainerBounds.list_reader;[apply indtype|exact Inside].
Qed.
Theorem indctors:Reader ScanCursorIndCtorList.scanIndCtors.
Proof.
 intros b i Inside;unfold ScanCursorIndCtorList.scanIndCtors,ScanCursorIndCtorList.scanIndCtorListLoop;rewrite ScanCursorIndCtorList.loop_spec.
 change(Bounds b i(ScanCursorList.scanList(Nat.eqb 123)ScanCursorIndCtor.scanIndCtor b i)).
 apply ScanContainerBounds.list_reader;[apply indctor|exact Inside].
Qed.
Theorem indrecs:Reader ScanCursorIndRecList.scanIndRecs.
Proof.
 intros b i Inside;unfold ScanCursorIndRecList.scanIndRecs,ScanCursorIndRecList.scanIndRecListLoop;rewrite ScanCursorIndRecList.loop_spec.
 change(Bounds b i(ScanCursorList.scanList(Nat.eqb 123)ScanCursorIndRec.scanIndRec b i)).
 apply ScanContainerBounds.list_reader;[apply indrec|exact Inside].
Qed.
Theorem inddecl:Reader ScanCursorIndDecl.scanIndDecl.
Proof.
 intros b i Inside;rewrite ScanCursorIndDecl.generic;apply mapped;apply ScanContainerBounds.object.
 - intros key field Selected xs p state InRange;destruct key;
   cbn[ScanCursorIndDecl.fields]in Selected;try discriminate;inversion Selected;subst field.
   all: first[apply ScanContainerBounds.slot|apply ScanContainerBounds.slot_drop];
   [first[apply ScanCursorBounds.natural|apply ScanCursorBounds.boolean|apply ScanCursorBounds.nat_list|apply ScanCursorBounds.string|apply ScanCursorBounds.quoted_nat|apply ScanCursorBounds.binder|apply ScanSpecialBounds.hints|apply strname|apply appexpr|apply lamexpr|apply forallexpr|apply letexpr|apply constexpr|apply projexpr|apply rule|apply indtype|apply indctor|apply rules|apply indrec|apply axiomdecl|apply defdecl|apply thmdecl|apply opaquedecl|apply quotdecl|apply indtypes|apply indctors|apply indrecs]|exact InRange].
 - exact Inside.
Qed.
End ScanObjectBounds.
Print Assumptions ScanObjectBounds.inddecl.
Print Assumptions ScanObjectBounds.defdecl.
