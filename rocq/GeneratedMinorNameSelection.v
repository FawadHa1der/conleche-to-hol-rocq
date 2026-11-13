(** Prefix minor selection only needs the checked constructor result to
    be determined by its name; repeated equal entries are harmless. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity BlockRecursor BlockRecCheck ClassCtorFacts AcceptedRecursorStages
  OpenTyping FlatPosMono HoleMono FlatTeleAcc U4Slots FieldInvariants CtorReturn
  CallTelescopeReading ClassFieldBounds MinorSlotFacts GeneratedMinorPrefix GeneratedMinorDepth GeneratedSlotList.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedMinorNameSelection.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping FlatPositivityMono.
Definition Functional(xs:list ClassCtor):=forall x y,In x xs->In y xs->cv_name(ctorVal x)=cv_name(ctorVal y)->x=y.
Lemma find_functional:forall xs,Functional xs->forall x,In x xs->
  find(fun y=>Name_eqb(cv_name(ctorVal y))(cv_name(ctorVal x)))xs=Some x.
Proof.
  induction xs as[|a xs ih];intros functional x inside;[contradiction|].
  cbn[find];destruct(Name_eqb(cv_name(ctorVal a))(cv_name(ctorVal x)))eqn:equal.
  - apply Name_eqb_eq in equal;rewrite(functional a x(or_introl eq_refl)inside equal);reflexivity.
  - destruct inside as[<-|inside];[rewrite Name_eqb_refl in equal;discriminate|].
    apply ih;[intros y z hy hz;apply functional;right;assumption|exact inside].
Qed.
Lemma inputs:forall A B(f:A->Result B)xs ys,resultMapM f xs=ret ys->forall y,In y ys->exists x,In x xs /\f x=ret y.
Proof.
  intros A B f xs;induction xs;intros ys run y inside;cbn[resultMapM]in run.
  - inversion run;subst;contradiction.
  - apply bind_ok in run as[v[head run]];apply bind_ok in run as[vs[tail run]];inversion run;subst ys.
    destruct inside as[<-|inside].
    + exists a;split;[left;reflexivity|exact head].
    + destruct(IHxs vs tail y inside)as[x[member checked]];exists x;split;[right;exact member|exact checked].
Qed.
Lemma checked_functional:forall ops env p tys rd ms c cs xs,
  classCtorsOf ops env p tys rd ms c cs=ret xs->
  (forall ca cb,In ca cs->In cb cs->cv_name(fst ca)=cv_name(fst cb)->ca=cb)->Functional xs.
Proof.
  intros ops env p tys rd ms c cs xs run functional x y hx hy names.
  destruct(inputs _ _ _ _ _ run x hx)as[ca[hca xa]].
  destruct(inputs _ _ _ _ _ run y hy)as[cb[hcb yb]].
  rewrite(AcceptedRecursorStages.ctor_value _ _ _ _ _ _ _ _ _ xa),
    (AcceptedRecursorStages.ctor_value _ _ _ _ _ _ _ _ _ yb)in names.
  pose proof(functional ca cb hca hcb names)as same;subst cb;rewrite xa in yb;inversion yb;reflexivity.
Qed.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem selected:forall g pre rd s c x meta,
  genSlots g=readSlots rd->prefixBinders g=Some pre->length(genParams g)=genNumParams g->
  classMinorSlot rd c(cv_name(ctorVal x))=ret(s,meta)->
  Functional(nth c(genCtors g)[])->In x(nth c(genCtors g)[])->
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
  intros g pre rd s c x meta slots prefix params minor functional inside scope declared walked motive arguments rows base values fit.
  destruct(MinorSlotFacts.prefix_minor g pre s c(cv_name(ctorVal x))meta x prefix params
    ltac:(rewrite slots;exact(ClassFieldBounds.classMinorSlot_read _ _ _ _ _ minor))
    (find_functional _ functional x inside))as[ty[selected generated]].
  pose proof(CallTelescopeReading.fields_nth pre 0 scope _ _ selected)as scoped;cbn[Nat.add]in scoped.
  assert(bound:genNumParams g+s<length pre)by(apply nth_error_Some;rewrite selected;discriminate).
  exists ty;split;[exact selected|split;[exact scoped|split]].
  - replace(length pre)with(genNumParams g+s+(length pre-(genNumParams g+s)))by lia.
    exact(GeneratedMinorDepth.depth _ _ _ _ _ generated(proj1 scoped)declared walked motive arguments rows _).
  - exact(GeneratedMinorPrefix.full_member C M H cval env phi pre scope base values fit _ _ selected).
Qed.
End Reading.
End GeneratedMinorNameSelection.
Print Assumptions GeneratedMinorNameSelection.selected.
