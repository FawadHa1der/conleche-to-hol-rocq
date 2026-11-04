(** Interpret an actual generated minor in the constructor environment
    using the positivity environment's already-proved domain/IH readings.
    Conservative semantic growth and finite name support suffice: no
    source checker callback is replayed in the later environment. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ReadNameSupport Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall BlockPositivity BlockRecursor
  OpenTyping HoleMono FlatTeleAcc U4Slots RecursiveHypothesis RecursiveMinor NormalTelescopeDomains
  GeneratedSlotList GeneratedMinorReading GeneratedMinorTypeReading GeneratedMinorResolution MinorTypeTransfer
  ResolvedReading ResolvedBlockValues InductiveValueTransfer.
Import ListNotations.
Unset Implicit Arguments.
Module GrowingMinorTypeReading.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping.
Lemma readFields_resolve:forall fs env dep,Forall(GeneratedMinorResolution.Resolves env)fs->
  ResolvedBlockValues.FieldsResolve env(FlatTelescopeAccessibility.readFields dep fs).
Proof.
  induction fs;intros env dep hf e he;[contradiction|].
  inversion hf as[|? ? ha htail];subst;destruct he as[<-|he];[apply GeneratedMinorResolution.read_resolves;assumption|exact(IHfs env(S dep)htail e he)].
Qed.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval cval':Name->(Name->nat)->V)(env env':Env)(phi:Name->nat).
Hypothesis lookup:ResolvedReading.LookupExt env env'.
Hypothesis values:ResolvedReading.ValuesExt cval cval' env.
Theorem generated_type:forall g c x dep ty fvs res ws ihs,
  minorTy g c x dep=Some ty->openPisAtFvars(ctorNumFields x)(ctorDeclared x)dep=Some(fvs,res)->
  targetPiDomsWith fvs(ctorWalked x)=Some ws->
  optionMapM(GeneratedMinorReading.ihType g x dep fvs ws)(seq 0(length(GeneratedSlotList.rows x)))=Some ihs->
  ConstructorU4Slots.FieldsScoped dep(map fvarTypeD fvs++ihs)->
  fvarRange(GeneratedMinorReading.conclusion g c x fvs res)<=dep+length(map fvarTypeD fvs++ihs)->
  GeneratedMinorResolution.Resolves env(ctorDeclared x)->GeneratedMinorResolution.Resolves env(ctorWalked x)->
  forall fs source target slots(value:list V->RecursiveMinor.Slot->V)(bound:list V->V),
  ResolvedBlockValues.FieldsResolve env fs->
  NormalTelescopeDomains.TypedReads cval env phi source target fs(FlatTelescopeAccessibility.readFields dep(map fvarTypeD fvs))->
  length slots=length(GeneratedSlotList.rows x)->
  (forall xs,HoleMonotonicity.SpineFit cval env phi source fs xs->forall l s,nth_error slots l=Some s->
    forall prior,length prior=l->exists ih,GeneratedMinorReading.ihType g x dep fvs ws l=Some ih /\
      interp cval env phi(HoleMonotonicity.consList prior(HoleMonotonicity.consList xs target))(readAt(dep+ctorNumFields x+l)ih)=value xs s)->
  (forall xs,HoleMonotonicity.SpineFit cval env phi source fs xs->forall prior,length prior=length ihs->
    interp cval' env' phi(HoleMonotonicity.consList prior(HoleMonotonicity.consList xs target))
      (readAt(dep+ctorNumFields x+length ihs)(GeneratedMinorReading.conclusion g c x fvs res))=bound xs)->
  interp cval' env' phi target(readAt dep ty)=
    RecursiveHypothesis.piArgs C M H cval env phi source fs(fun xs=>RecursiveMinor.arrowTypes C M H(map(value xs)slots)(bound xs)).
Proof.
  intros g c x dep ty fvs res ws ihs ht ho hw hi hscope hbound hdecl hwalk fs source target slots value bound hresolve hdomains hlen hrows hleaf.
  pose proof(ResolvedBlockValues.fields_read C M H cval cval' env env' lookup values phi fs hresolve)as hfs.
  destruct(GeneratedMinorResolution.open_domains _ _ _ _ _ ho env hdecl)as[hfields hres].
  pose proof(ResolvedBlockValues.fields_read C M H cval cval' env env' lookup values phi _ (readFields_resolve _ env dep hfields))as hgs.
  rewrite(MinorTypeTransfer.piArgs C M H cval cval' env env' phi phi fs hfs source source _ _ (fun _=>eq_refl)ltac:(intros;reflexivity)).
  apply(GeneratedMinorTypeReading.generated_type C M H cval' env' phi g c x dep ty fvs res ws ihs ht ho hw hi hscope hbound).
  - exact(MinorTypeTransfer.typedReads C M H cval cval' env env' phi phi fs _ hfs hgs source target source target
      (fun _=>eq_refl)(fun _=>eq_refl)hdomains).
  - exact hlen.
  - intros xs hx l s hs prior hp.
    apply(InductiveValueTransfer.spineFit_transfer C M H cval cval' env env' phi phi fs hfs xs source source(fun _=>eq_refl))in hx.
    destruct(hrows xs hx l s hs prior hp)as[ih[hih hr]].
    exists ih;split;[exact hih|].
    rewrite(ReadNameSupport.reading cval cval' env env' lookup values _
      (GeneratedMinorResolution.generated_ih env g x dep fvs res ws l ih ho hw hwalk hih)phi _);exact hr.
  - intros xs hx prior hp;apply hleaf;[|exact hp].
    apply(InductiveValueTransfer.spineFit_transfer C M H cval cval' env env' phi phi fs hfs xs source source(fun _=>eq_refl));exact hx.
Qed.
End Reading.
End GrowingMinorTypeReading.
Print Assumptions GrowingMinorTypeReading.generated_type.
