(** Result-index expressions of generated minors retain their readings
    after constructors are installed. Their actual opener is taken from
    the old resolved declaration; no checker operation is replayed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import ReadNameSupport Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity BlockRecursor OpenTyping GeneratedMinorConclusion GeneratedMinorResolution ResolvedReading.
Import ListNotations.
Unset Implicit Arguments.
Module GrowingMinorIndices.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping GeneratedMinorResolution.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval cval':Name->(Name->nat)->V)(env env':Env)(phi:Name->nat).
Hypothesis lookup:ResolvedReading.LookupExt env env'.
Hypothesis values:ResolvedReading.ValuesExt cval cval' env.
Theorem indices:forall g c dep n res,Resolves env res->forall rho,
  GeneratedMinorConclusion.indices C M H cval' env' phi g c dep n res rho=
  GeneratedMinorConclusion.indices C M H cval env phi g c dep n res rho.
Proof.
  intros g c dep n res hr rho;unfold GeneratedMinorConclusion.indices;apply map_ext_in;intros a ha.
  apply(ReadNameSupport.reading cval cval' env env' lookup values);apply read_resolves.
  pose proof(args_resolve res env hr)as hargs;rewrite Forall_forall in hargs;apply hargs.
  rewrite <-(firstn_skipn(majorNumParams(nth c(genClasses g)defaultMajor))(getAppArgs res));apply in_or_app;right;exact ha.
Qed.
Theorem opened_indices:forall g c x dep fvs res,
  openPisAtFvars(ctorNumFields x)(ctorDeclared x)dep=Some(fvs,res)->Resolves env(ctorDeclared x)->forall rho,
  GeneratedMinorConclusion.indices C M H cval' env' phi g c dep(ctorNumFields x)res rho=
  GeneratedMinorConclusion.indices C M H cval env phi g c dep(ctorNumFields x)res rho.
Proof. intros g c x dep fvs res ho hr rho;apply indices;exact(proj2(open_domains _ _ _ _ _ ho env hr)). Qed.
End Reading.
End GrowingMinorIndices.
Print Assumptions GrowingMinorIndices.opened_indices.
