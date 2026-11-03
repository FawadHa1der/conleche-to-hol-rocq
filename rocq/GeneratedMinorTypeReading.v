(** Interpret the exact generated minor as normalized constructor fields,
    the source-ordered graph IH slots, and its motive conclusion. Field
    equality and IH rows come from the proved domain/runtime bridges; the
    remaining conclusion-reading obligation is displayed explicitly. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall BlockPositivity BlockRecursor
  OpenSyntaxFacts OpenTyping HoleMono FlatTeleAcc U4Slots FieldInvariants CtorReturn FlatFieldTelescope
  RecursiveHypothesis RecursiveMinor NormalTelescopeDomains TelescopeFunctionReading GeneratedRecursorTypeReading
  GeneratedSlotList GeneratedMinorReading MinorArrowReading.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedMinorTypeReading.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping.
Lemma parts_exact:forall g c x dep ty fvs res ws ihs,
  minorTy g c x dep=Some ty->openPisAtFvars(ctorNumFields x)(ctorDeclared x)dep=Some(fvs,res)->
  targetPiDomsWith fvs(ctorWalked x)=Some ws->
  optionMapM(GeneratedMinorReading.ihType g x dep fvs ws)(seq 0(length(GeneratedSlotList.rows x)))=Some ihs->
  ty=closeTelescope(map fvarTypeD fvs++ihs)dep(GeneratedMinorReading.conclusion g c x fvs res).
Proof.
  intros g c x dep ty fvs res ws ihs ht ho hw hi.
  destruct(GeneratedMinorReading.minor_parts _ _ _ _ _ ht)as[vs[tail[walked[ihs'[ho'[hw'[hi' he]]]]]]].
  rewrite ho in ho';inversion ho';subst vs tail;rewrite hw in hw';inversion hw';subst walked;rewrite hi in hi';inversion hi';subst ihs';exact he.
Qed.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem generated_type:forall g c x dep ty fvs res ws ihs,
  minorTy g c x dep=Some ty->openPisAtFvars(ctorNumFields x)(ctorDeclared x)dep=Some(fvs,res)->
  targetPiDomsWith fvs(ctorWalked x)=Some ws->
  optionMapM(GeneratedMinorReading.ihType g x dep fvs ws)(seq 0(length(GeneratedSlotList.rows x)))=Some ihs->
  ConstructorU4Slots.FieldsScoped dep(map fvarTypeD fvs++ihs)->
  fvarRange(GeneratedMinorReading.conclusion g c x fvs res)<=dep+length(map fvarTypeD fvs++ihs)->
  forall fs source target slots(value:list V->RecursiveMinor.Slot->V)(bound:list V->V),
  NormalTelescopeDomains.TypedReads cval env phi source target fs(FlatTelescopeAccessibility.readFields dep(map fvarTypeD fvs))->
  length slots=length(GeneratedSlotList.rows x)->
  (forall xs,HoleMonotonicity.SpineFit cval env phi source fs xs->forall l s,nth_error slots l=Some s->
    forall prior,length prior=l->exists ih,GeneratedMinorReading.ihType g x dep fvs ws l=Some ih /\
      interp cval env phi(HoleMonotonicity.consList prior(HoleMonotonicity.consList xs target))(readAt(dep+ctorNumFields x+l)ih)=value xs s)->
  (forall xs,HoleMonotonicity.SpineFit cval env phi source fs xs->forall prior,length prior=length ihs->
    interp cval env phi(HoleMonotonicity.consList prior(HoleMonotonicity.consList xs target))
      (readAt(dep+ctorNumFields x+length ihs)(GeneratedMinorReading.conclusion g c x fvs res))=bound xs)->
  interp cval env phi target(readAt dep ty)=
    RecursiveHypothesis.piArgs C M H cval env phi source fs(fun xs=>RecursiveMinor.arrowTypes C M H(map(value xs)slots)(bound xs)).
Proof.
  intros g c x dep ty fvs res ws ihs ht ho hw hi hscope hbound fs source target slots value bound hdomains hlen hrows hleaf.
  rewrite(parts_exact g c x dep ty fvs res ws ihs ht ho hw hi).
  rewrite(TelescopeFunctionReading.closePi_read C M H cval env phi _ _ _ hscope hbound).
  rewrite GeneratedRecursorTypeReading.fields_append,GeneratedRecursorTypeReading.piArgs_append.
  apply(NormalTelescopeDomains.types C M H cval env phi fs _ source target hdomains);intros xs hx.
  pose proof(proj1(OpenSyntaxFacts.openPisAtFvars_vars _ _ _ _ _ ho))as hfvs.
  rewrite !length_map,hfvs.
  apply(MinorArrowReading.generated_arrows C M H cval env phi g x dep fvs ws ihs slots(value xs)(HoleMonotonicity.consList xs target)
    hi hlen(hrows xs hx));intros prior hprior.
  pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ hprior)as hpl;
    rewrite ConstructorFieldInvariants.readFields_length in hpl.
  rewrite <-FlatFieldTelescope.consList_append,length_app,length_map,hfvs.
  replace(dep+(ctorNumFields x+length ihs))with(dep+ctorNumFields x+length ihs)by lia.
  exact(hleaf xs hx prior hpl).
Qed.
End Reading.
End GeneratedMinorTypeReading.
Print Assumptions GeneratedMinorTypeReading.generated_type.
