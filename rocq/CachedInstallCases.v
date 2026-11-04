(** Exact successful phase-A cases, exposing a deferred record's own
    guards, pushed declaration and pre-push visibility. The classifier is
    a proof view of the existing driver and adds no runtime tests. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockInstall CoreNative SourceTrustStage SourceIndex SourceCheckerSplit SourceDeferredReassembly
  CachedState CachedDeclarationChecks CachedIndexedValues CachedPending CachedInstallDriver.
Import ListNotations.
Unset Implicit Arguments.
Module CachedInstallCases.
Import BlockInstallation CachedState CachedDeclarationChecks.
Module S:=SourceCheckerSplit.
Module D:=CachedInstallDriver.
Definition deferred d:option(S.ValueGroup*ReducibilityHint):=match d with
  |DeclDefn cv value hint=>if Name_mem(cv_name cv)CoreNative.natOpNames ||Name_mem(cv_name cv)CoreNative.natDivModNames then None
    else Some(S.mkValueGroup S.DefinitionValue cv value,hint)
  |DeclThm cv value=>Some(S.mkValueGroup S.TheoremValue cv value,HintOpaque)
  |DeclOpaque cv value=>if Name_mem(cv_name cv)SourceTrustStage.reduceOpNames then None
    else Some(S.mkValueGroup S.OpaqueValue cv value,HintOpaque)
  |_=>None end.
Definition record i fe g:=CachedPending.mkPending g i(SourceIndex.visibleBelow fe).
Theorem chosen:forall d g hint,deferred d=Some(g,hint)->
  d=SourceDeferredReassembly.declaration g hint/\SourceDeferredReassembly.ordinary g.
Proof.
  intros d g hint h;destruct d;cbn[deferred]in h;try discriminate.
  - destruct(Name_mem(cv_name val)CoreNative.natOpNames ||Name_mem(cv_name val)CoreNative.natDivModNames)eqn:hn;
      [discriminate|inversion h;subst;split;[reflexivity|exact hn]].
  - inversion h;subst;split;[reflexivity|exact I].
  - destruct(Name_mem(cv_name val)SourceTrustStage.reduceOpNames)eqn:hn;
      [discriminate|inversion h;subst;split;[reflexivity|exact hn]].
Qed.
Theorem immediate:forall immediate i fe pend d,deferred d=None->D.step immediate i fe pend d=D.keep immediate fe pend d.
Proof.
  intros immediate i fe pend d h;destruct d;try reflexivity;cbn[deferred]in h;try discriminate;cbn[D.step].
  - destruct(Name_mem(cv_name val)CoreNative.natOpNames ||Name_mem(cv_name val)CoreNative.natDivModNames);[reflexivity|discriminate].
  - destruct(Name_mem(cv_name val)SourceTrustStage.reduceOpNames);[reflexivity|discriminate].
Qed.
Lemma value_guards:forall fe cv value s out,D.valueGuards fe cv value s=ret(tt,out)->
  CachedIndexedValues.header fe cv=ret tt/\CachedIndexedValues.valueGuards fe cv value=ret tt.
Proof.
  intros fe cv value s out h;unfold D.valueGuards in h;apply bind_run in h as[[][post[hf h]]];
    apply bind_run in h as[[][post'[hh hv]]];apply lift_run in hh as[hh he];apply lift_run in hv as[hv he'];auto.
Qed.
Theorem installed:forall immediate i fe pend d g hint s fe' pend' out,
  deferred d=Some(g,hint)->D.step immediate i fe pend d s=ret((fe',pend'),out)->
  CachedIndexedValues.header fe(S.header g)=ret tt/\
  (S.kind g<>S.TheoremValue->CachedIndexedValues.valueGuards fe(S.header g)(S.value g)=ret tt)/\
  fe'=SourceIndex.push fe(SourceDeferredReassembly.info g hint)/\pend'=pend++[record i fe g].
Proof.
  intros immediate i fe pend d g hint s fe' pend' out hd hr;destruct d;cbn[deferred]in hd;try discriminate.
  - destruct(Name_mem(cv_name val)CoreNative.natOpNames ||Name_mem(cv_name val)CoreNative.natDivModNames)eqn:hn;[discriminate|].
    inversion hd;subst g hint;cbn[D.step]in hr;rewrite hn in hr;apply bind_run in hr as[[][post[hg hr]]].
    destruct(value_guards fe val value s post hg)as[hh hv];inversion hr;subst fe' pend'.
    split;[exact hh|split;[intro;exact hv|split;reflexivity]].
  - inversion hd;subst g hint;cbn[D.step]in hr;apply bind_run in hr as[[][post[hfl hr]]];apply bind_run in hr as[[][post'[hh hr]]].
    apply lift_run in hh as[hh he];inversion hr;subst fe' pend';split;[exact hh|split;[intro hn;exfalso;apply hn;reflexivity|split;reflexivity]].
  - destruct(Name_mem(cv_name val)SourceTrustStage.reduceOpNames)eqn:hn;[discriminate|].
    inversion hd;subst g hint;cbn[D.step]in hr;rewrite hn in hr;apply bind_run in hr as[[][post[hg hr]]].
    destruct(value_guards fe val value s post hg)as[hh hv];inversion hr;subst fe' pend'.
    split;[exact hh|split;[intro;exact hv|split;reflexivity]].
Qed.
End CachedInstallCases.
Print Assumptions CachedInstallCases.installed.
