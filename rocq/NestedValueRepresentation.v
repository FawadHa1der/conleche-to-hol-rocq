(** The retained full-nested data and the existing named-value storage
    representation define the same LFP, hole frame and constructor values.
    Equality is proved at actual member coordinates, without function
    extensionality on syntax tables or any flat positivity judgment. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Syntax Denotes Semantics
  BlockPositivity HoleMono HoleFrame IndexedCtor InductiveValues InductiveValueTransfer FlatBlockAccess FlatBlockValues
  CurriedConstructorInstall FormerReplacementReading OpenTyping NestedRootData NestedSemanticData SourceNestedBlockAccessibility.
Import ListNotations.
Unset Implicit Arguments.
Module NestedValueRepresentation.
Import BlockPositivity.
Section Values.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(data:list(list NestedRootData.Datum)).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation fields:=(SourceNestedBlockAccessibility.fields ctx(fun m=>nth m data[])).
Local Abbreviation results:=(SourceNestedBlockAccessibility.results ctx(fun m=>nth m data[])).
Definition carrier params:=IndexedConstructors.carrier C M H cval env phi w k u
  (MemberHoleFrames.indices C M H cval env phi u ids params)(MemberHoleFrames.frame C M H cval env phi k u ids params)fields results.
Definition frame params:=MemberHoleFrames.frame C M H cval env phi k u ids params(carrier params).
Definition constructor params:=InductiveValues.constructorValue C M H cval env phi w k u
  (MemberHoleFrames.indices C M H cval env phi u ids params)(MemberHoleFrames.frame C M H cval env phi k u ids params)fields results.
Theorem carrier_equal:forall params m,m<k->
  CurriedConstructorInstallation.carrierAt C M H cval env phi ctx w u ids(NestedSemanticData.table data)params m=carrier params m.
Proof.
  intros params m bound;unfold CurriedConstructorInstallation.carrierAt,AcceptedInductiveValues.carrier,carrier,IndexedConstructors.carrier.
  apply(Tuples.lfpTuple_congr C M H w k _ _ _ _);[intros;reflexivity| |exact bound].
  intros X candidate q member;unfold IndexedConstructors.operator;rewrite NestedSemanticData.fields,NestedSemanticData.results;reflexivity.
Qed.
Theorem frame_equal:forall params i,
  CurriedConstructorInstallation.frameAt C M H cval env phi ctx w u ids(NestedSemanticData.table data)params i=frame params i.
Proof.
  intros params i;unfold CurriedConstructorInstallation.frameAt,frame,MemberHoleFrames.frame.
  destruct(i<?k)eqn:bound;[apply Nat.ltb_lt in bound|reflexivity].
  unfold MemberHoleFrames.holeVal;apply(InductiveValueTransfer.holeFam_transfer C M H cval cval env env phi phi).
  - intros e inside rho;reflexivity.
  - intros q;reflexivity.
  - intros xs;rewrite carrier_equal by lia;reflexivity.
Qed.
Theorem constructor_equal:forall params m j,
  CurriedConstructorInstallation.constructorAt C M H cval env phi ctx w u ids(NestedSemanticData.table data)params m j=constructor params m j.
Proof.
  intros params m j;unfold CurriedConstructorInstallation.constructorAt,AcceptedInductiveValues.constructor,constructor,InductiveValues.constructorValue.
  rewrite NestedSemanticData.fields.
  apply(InductiveValueTransfer.holeFam_transfer C M H cval cval env env phi phi).
  - intros e inside rho;reflexivity.
  - exact(frame_equal params).
  - intros xs;reflexivity.
Qed.
Theorem curried_equal:forall base pds m j,
  CurriedConstructorInstallation.curried C M H cval env phi ctx w u ids(NestedSemanticData.table data)base pds m j=
  MemberHoleFrames.holeFam C M H cval env phi base pds(fun xs=>constructor(HoleMonotonicity.consList xs base)m j).
Proof.
  intros;unfold CurriedConstructorInstallation.curried;apply(InductiveValueTransfer.holeFam_transfer C M H cval cval env env phi phi).
  - intros e inside rho;reflexivity.
  - intros i;reflexivity.
  - intros xs;apply constructor_equal.
Qed.
Theorem applications:forall params names us ds holes dep,
  FormerReplacementReading.FormerApplications cval env phi names us ds holes dep
    (CurriedConstructorInstallation.frameAt C M H cval env phi ctx w u ids(NestedSemanticData.table data)params)->
  FormerReplacementReading.FormerApplications cval env phi names us ds holes dep(frame params).
Proof.
  intros params names us ds holes dep applications m c h name hole.
  specialize(applications m c h name hole).
  assert(reads:forall e,interp cval env phi
    (CurriedConstructorInstallation.frameAt C M H cval env phi ctx w u ids(NestedSemanticData.table data)params)e=
    interp cval env phi(frame params)e).
  { intro e;apply interp_ext;exact(frame_equal params). }
  rewrite(reads(EConst c us)),(reads(OpenTyping.readAt dep h))in applications.
  assert(arguments:map(fun e=>interp cval env phi
    (CurriedConstructorInstallation.frameAt C M H cval env phi ctx w u ids(NestedSemanticData.table data)params)(OpenTyping.readAt dep e))ds=
    map(fun e=>interp cval env phi(frame params)(OpenTyping.readAt dep e))ds).
  { apply map_ext;intros;apply reads. }
  rewrite arguments in applications;exact applications.
Qed.
End Values.
End NestedValueRepresentation.
Print Assumptions NestedValueRepresentation.curried_equal.
