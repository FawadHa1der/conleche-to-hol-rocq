(** The minor selected from the fitted generated prefix has its actual
    generated type at the full rule prefix. Transport uses scoped source
    expressions and the proved generator depth equation, not Pi injectivity. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenTyping FlatPosMono HoleMono FlatTeleAcc U4Slots
  CtorReturn FieldInvariants FlatFieldTelescope CallTelescopeReading GeneratedPrefixValues GeneratedIHReading
  MinorSlotFacts GeneratedMinorDepth GeneratedSlotList.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedMinorPrefix.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping FlatPositivityMono.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem full_member:forall pre,ConstructorU4Slots.FieldsScoped 0 pre->forall base values,
  HoleMonotonicity.SpineFit cval env phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall i ty,nth_error pre i=Some ty->
  P.mem C(nth i values(P.pt C M))
    (interp cval env phi(HoleMonotonicity.consList values base)(readAt(length pre)ty)).
Proof.
  intros pre scope base values fit i ty selected.
  pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ fit)as len.
  rewrite ConstructorFieldInvariants.readFields_length in len.
  assert(bound:i<length pre)by(apply nth_error_Some;rewrite selected;discriminate).
  pose proof(CallTelescopeReading.fields_nth pre 0 scope i ty selected)as scoped;cbn[Nat.add]in scoped.
  pose proof(GeneratedIHReading.old_read C M H cval env phi ty i scoped(skipn i values)
    (HoleMonotonicity.consList(firstn i values)base))as same.
  rewrite FlatFieldTelescope.consList_append,firstn_skipn,length_skipn in same.
  replace(i+(length values-i))with(length pre)in same by lia.
  destruct(GeneratedPrefixValues.fit_lookup C M H cval env phi pre 0 base values fit i ty selected)as[v[value typed]].
  cbn[Nat.add]in typed;rewrite(nth_error_nth _ _ (P.pt C M)value).
  unfold ST in *;rewrite same;exact typed.
Qed.
Theorem selected:forall g pre rd s c x meta,
  genSlots g=readSlots rd->prefixBinders g=Some pre->length(genParams g)=genNumParams g->
  classMinorSlot rd c(cv_name(ctorVal x))=ret(s,meta)->
  NoDup(map(fun x'=>cv_name(ctorVal x'))(nth c(genCtors g)[]))->In x(nth c(genCtors g)[])->
  ConstructorU4Slots.FieldsScoped 0 pre->
  fvarRange(ctorDeclared x)<=genNumParams g+s->fvarRange(ctorWalked x)<=genNumParams g+s->
  fvarRange(motVar g c)<=genNumParams g+s->
  (forall a,In a(majorArgs(nth c(genClasses g)defaultMajor))->fvarRange a<=genNumParams g+s)->
  (forall row,In row(GeneratedSlotList.rows x)->fvarRange(motVar g(fst(snd row)))<=genNumParams g+s)->
  forall base values,HoleMonotonicity.SpineFit cval env phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  exists ty,nth_error pre(genNumParams g+s)=Some ty /\
    Scoped(genNumParams g+s)ty /\minorTy g c x(length pre)=Some ty /\
    P.mem C(nth(genNumParams g+s)values(P.pt C M))
      (interp cval env phi(HoleMonotonicity.consList values base)(readAt(length pre)ty)).
Proof.
  intros g pre rd s c x meta slots prefix params minor unique inside scope declared walked motive arguments rows base values fit.
  destruct(MinorSlotFacts.checked_prefix_minor g pre rd s c x meta slots prefix params minor unique inside)
    as[ty[selected generated]].
  pose proof(CallTelescopeReading.fields_nth pre 0 scope _ _ selected)as scoped;cbn[Nat.add]in scoped.
  assert(bound:genNumParams g+s<length pre)by(apply nth_error_Some;rewrite selected;discriminate).
  exists ty;split;[exact selected|split;[exact scoped|split]].
  - replace(length pre)with(genNumParams g+s+(length pre-(genNumParams g+s)))by lia.
    exact(GeneratedMinorDepth.depth _ _ _ _ _ generated(proj1 scoped)declared walked motive arguments rows _).
  - exact(full_member pre scope base values fit _ _ selected).
Qed.
End Reading.
End GeneratedMinorPrefix.
Print Assumptions GeneratedMinorPrefix.selected.
