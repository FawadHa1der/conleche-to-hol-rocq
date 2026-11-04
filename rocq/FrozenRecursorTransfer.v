(** Transfer the graph and outer prefix readings independently. The full
    recursor retains separate source models for its checked LFP and its
    generated binders; all graph transfer premises concern retained source
    syntax and validated recursive targets/slots. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenTyping FlatPosMono FlatTeleAcc FlatBlockAccess HoleMono HoleFrame InductiveValueTransfer
  FlatFieldTelescope TelescopeRecursiveCalls RecursiveMinor RecursorValueTransfer FrozenBlockRecursor.
Import ListNotations.
Unset Implicit Arguments.
Module FrozenRecursorTransfer.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Section Transfer.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval cval':Name->(Name->nat)->V)(env env':Env)(phi phi':Name->nat)(ctx:NestCtx)
  (w:nat)(u u':nat->nat)(ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation reads:=(InductiveValueTransfer.FieldsEq C M H cval cval' env env' phi phi').
Hypothesis levels:forall m,m<k->u m=u' m.
Hypothesis indices_read:forall m,m<k->reads(ids m).
Hypothesis fields_read:forall m,m<k->forall fs,In fs(FlatBlockAccessibility.fields ctx data m)->reads fs.
Hypothesis results_read:forall m,m<k->forall j,reads(nth j(FlatBlockAccessibility.results ctx data m)[]).
Hypothesis paths_read:forall m d l nf ds leaf t,m<k->In d(data m)->
  nth_error(FlatBlockAccessibility.datumNormals d)l=Some nf->
  TelescopeRecursiveCalls.LeafPath ctx ids(hiAt ctx 0+l)nf ds leaf t->
  reads(FlatTelescopeAccessibility.readFields(hiAt ctx 0+l)ds) /\
  reads(map(readAt(hiAt ctx 0+l+length ds))(getAppArgs leaf)).
Hypothesis targets:forall m d l kind t nf,m<k->In d(data m)->
  nth_error(FlatBlockAccessibility.datumKinds d)l=Some kind->FlatFieldTelescope.Targets kind t->
  nth_error(FlatBlockAccessibility.datumNormals d)l=Some nf->t<k.
Variables(prefix_cval prefix_cval':Name->(Name->nat)->V)(prefix_env prefix_env':Env).
Variables(base:nat->V)(prefix:list Expr)(outLevel:nat)(motivePos:nat->nat)(minorPos:nat->nat->nat)
  (slots:nat->nat->list RecursiveMinor.Slot).
Hypothesis prefix_read:InductiveValueTransfer.FieldsEq C M H prefix_cval prefix_cval' prefix_env prefix_env' phi phi' prefix.
Hypothesis slots_checked:forall m j d,m<k->nth_error(data m)j=Some d->Forall(RecursiveMinor.SlotOk ctx ids d)(slots m j).
Theorem value_transfer:forall m,m<k->
  FrozenBlockRecursor.value C M H cval prefix_cval env prefix_env phi ctx w u ids data base prefix outLevel motivePos minorPos slots m=
  FrozenBlockRecursor.value C M H cval' prefix_cval' env' prefix_env' phi' ctx w u' ids data base prefix outLevel motivePos minorPos slots m.
Proof.
  intros m hm;unfold FrozenBlockRecursor.value;
    apply(InductiveValueTransfer.holeFam_transfer C M H prefix_cval prefix_cval' prefix_env prefix_env' phi phi');[exact prefix_read|intro i;reflexivity|].
  intro values;apply(RecursorValueTransfer.curried_transfer C M H cval cval' env env' phi phi' ctx w u u' ids _ data
    levels indices_read fields_read results_read paths_read targets outLevel _ _ slots slots_checked m hm).
Qed.
End Transfer.
End FrozenRecursorTransfer.
Print Assumptions FrozenRecursorTransfer.value_transfer.
