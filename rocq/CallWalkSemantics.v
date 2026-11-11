(** TargetCallWalk's semantic step over the full nested field path.
    The generated argument telescope is related by the actual parallel
    substitution; holes may vary, while every hole-free index retains
    exactly its rule-side reading. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping FlatPosMono HoleMono FlatTeleAcc U4Slots
  CtorReturn FieldInvariants NestedFieldLeaf NestedFieldPathReading CallSubstitutionSyntax
  CallSubstitutionReading CallTelescopeReading RecursiveIndexReading.
Import ListNotations.
Unset Implicit Arguments.
Module CallWalkSemantics.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono CallSubstitutionSyntax.
Lemma path_scoped:forall ctx prog d nf ds leaf,NestedFieldLeaf.Path ctx prog d nf ds leaf->
  ConstructorU4Slots.FieldsScoped d ds.
Proof. intros ctx prog d nf ds leaf path;induction path;[exact I|split;assumption]. Qed.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem agree_cons:forall d lo hi(source target:nat->V),
  HoleMonotonicity.AgreeOff(HoleMonotonicity.closedHoles d lo hi)source target->forall ys,
  HoleMonotonicity.AgreeOff(HoleMonotonicity.closedHoles(d+length ys)lo hi)
    (HoleMonotonicity.consList ys source)(HoleMonotonicity.consList ys target).
Proof.
  intros d lo hi source target agree ys i outside;destruct(Nat.lt_ge_cases i(length ys))as[low|high].
  - apply ConstructorReturnReading.consList_low;exact low.
  - rewrite !ConstructorReturnReading.consList_high by exact high;apply agree.
    intro inside;apply outside;unfold HoleMonotonicity.closedHoles in *;lia.
Qed.
Theorem index:forall b D s,(forall i,i<b->Scoped D(s i))->forall lo hi names rule walk,
  HoleMonotonicity.AgreeOff(HoleMonotonicity.closedHoles b lo hi)
    (CallSubstitutionReading.frame cval env phi b D s rule)walk->forall ys e a,
  Scoped(b+length ys)e->nestOcc names lo hi e=false->ErasedEq a(substFvars b D s e)->
  interp cval env phi(HoleMonotonicity.consList ys rule)(readAt(D+length ys)a)=
  interp cval env phi(HoleMonotonicity.consList ys walk)(readAt(b+length ys)e).
Proof.
  intros b D s safe lo hi names rule walk agree ys e a[range bound]free equal.
  rewrite(CallSubstitutionReading.erased_substituted cval env phi b D s safe ys rule e a range bound equal).
  eapply HoleMonotonicity.interp_noBVar;[eapply HoleMonotonicity.readAt_noBVar;eassumption|apply agree_cons;exact agree].
Qed.
Theorem walked:forall ctx prog b D nf ds leaf ws s,
  NestedFieldLeaf.Path ctx prog b nf ds leaf->Scoped(b+length ds)leaf->hiAt ctx(length prog)<=b->
  (forall i,i<b->Scoped D(s i))->length ds=length ws->
  (forall j a w,nth_error ds j=Some a->nth_error ws j=Some w->ErasedEq w(substFvars b D s a))->
  forall rule walk,HoleMonotonicity.AgreeOff(HoleMonotonicity.closedHoles b(ctxNumParams ctx)(hiAt ctx(length prog)))
    (CallSubstitutionReading.frame cval env phi b D s rule)walk->
  TypeAt cval env phi walk b nf->forall f,f ∈ˢ interp cval env phi walk(readAt b nf)->forall ys,
  HoleMonotonicity.SpineFit cval env phi rule(FlatTelescopeAccessibility.readFields D ws)ys->
  length ys=length ws /\TypeAt cval env phi(HoleMonotonicity.consList ys walk)(b+length ys)leaf /\
  SpineModel.apps f ys ∈ˢ SpineModel.apps
    (interp cval env phi(HoleMonotonicity.consList ys walk)(readAt(b+length ys)(getAppFn leaf)))
    (map(fun a=>interp cval env phi(HoleMonotonicity.consList ys walk)(readAt(b+length ys)a))(getAppArgs leaf)) /\
  forall j e a,nth_error(getAppArgs leaf)j=Some e->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))e=false->
    ErasedEq a(substFvars b D s e)->
    interp cval env phi(HoleMonotonicity.consList ys rule)(readAt(D+length ys)a)=
    interp cval env phi(HoleMonotonicity.consList ys walk)(readAt(b+length ys)e).
Proof.
  intros ctx prog b D nf ds leaf ws s path leaf_scope depth safe count tied rule walk agree typed f element ys fitted.
  pose proof(proj1(CallTelescopeReading.fitted cval env phi ds ws b D s(path_scoped _ _ _ _ _ _ path)safe count tied rule ys)fitted)as substituted.
  pose proof(NestedFieldPathReading.fit_congr C M H cval env phi ctx prog b nf ds leaf path depth _ _ agree ys substituted)as walkfit.
  pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ fitted)as size.
  rewrite ConstructorFieldInvariants.readFields_length in size.
  destruct(NestedFieldPathReading.apply_path C M H cval env phi ctx prog b nf ds leaf path walk f typed element ys walkfit)as[leaf_type application].
  assert(walk_size:length ys=length ds)by lia;rewrite <-walk_size in leaf_type,application,leaf_scope.
  split;[exact size|split;[exact leaf_type|split]].
  - rewrite(readAt_appFn leaf(b+length ys)),SpineModel.interp_apps,map_map in application;exact application.
  - intros j e a found free equal;apply(index b D s safe(ctxNumParams ctx)(hiAt ctx(length prog))(ctxNames ctx)rule walk agree ys e a).
    + apply(RecursiveIndexReading.args_scoped leaf(b+length ys)leaf_scope);eapply nth_error_In;exact found.
    + exact free.
    + exact equal.
Qed.
End Reading.
End CallWalkSemantics.
Print Assumptions CallWalkSemantics.walked.
