(** The actual reopened IH domains are scoped and have the same readings
    as the retained recursive path. Scope and fitting are derived from
    the image map and the checked path, not assumed for generated IHs. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity BlockRecursor
  OpenTyping FlatPosMono HoleMono FlatTeleAcc U4Slots FlatFieldTelescope TelescopeRecursiveCalls
  RestoredCtorReading RestoredTelescopeSyntax RestoredTelescopeReading RestoredRecursivePath RestoredFieldPaths
  OpenTelescopeReading FreeReplacementReading.
Import ListNotations.
Unset Implicit Arguments.
Module RestoredPathDomains.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping FlatPositivityMono
  RestoredTelescopeSyntax RestoredTelescopeReading RestoredRecursivePath.
Lemma replace_bvarBound:forall e f,ClosedImages f->bvarBound(replaceFVars f e)=bvarBound e.
Proof.
  induction e;intros f hf;cbn[replaceFVars bvarBound];try reflexivity;
    try(rewrite IHe by exact hf);try(rewrite IHe1,IHe2 by exact hf);try(rewrite IHe3 by exact hf);try reflexivity.
  destruct(f n)as[x|]eqn:hx;[exact(hf n x hx)|reflexivity].
Qed.
Lemma replace_fvarRange:forall e ds dt f,fvarRange e<=ds->SafeImages ds dt f->fvarRange(replaceFVars f e)<=dt.
Proof.
  induction e;intros ds dt f he hs;cbn[fvarRange]in he;cbn[replaceFVars fvarRange];try lia.
  - destruct hs as[him hnone];destruct(f n)as[x|]eqn:hx.
    + exact(proj1(him n x ltac:(lia)hx)).
    + cbn[fvarRange];specialize(hnone n ltac:(lia)hx);lia.
  - apply Nat.max_lub;[apply(IHe1 ds dt f)|apply(IHe2 ds dt f)];try exact hs;lia.
  - apply Nat.max_lub;[apply(IHe1 ds dt f)|apply(IHe2 ds dt f)];try exact hs;lia.
  - apply Nat.max_lub;[apply(IHe1 ds dt f)|apply(IHe2 ds dt f)];try exact hs;lia.
  - apply Nat.max_lub;[apply Nat.max_lub;[apply(IHe1 ds dt f)|apply(IHe2 ds dt f)]|apply(IHe3 ds dt f)];try exact hs;lia.
  - apply(IHe ds dt f);assumption.
Qed.
Theorem replace_scoped:forall e ds dt f,Scoped ds e->ClosedImages f->SafeImages ds dt f->Scoped dt(replaceFVars f e).
Proof. intros e ds dt f[hf hb]hc hs;split;[apply(replace_fvarRange e ds dt f hf hs)|rewrite replace_bvarBound by exact hc;exact hb]. Qed.
Theorem reopened_scope:forall ctx ids ds nf fs leaf t,
  TelescopeRecursiveCalls.LeafPath ctx ids ds nf fs leaf t->forall f dt,ClosedImages f->SafeImages ds dt f->
  ConstructorU4Slots.FieldsScoped dt(map fvarTypeD(restoredVars f ds dt fs)) /\
  Scoped(dt+length fs)(replaceFVars(imagesAfter f ds(restoredVars f ds dt fs))leaf).
Proof.
  intros ctx ids ds nf fs leaf t hp f dt hc hs;pose proof(leafPath_open _ _ _ _ _ _ _ hp f dt hc)as ho.
  assert(hnf:Scoped ds nf).
  { destruct hp as[hpath[hleaf _]];destruct(path_telescope _ _ _ _ _ hpath)as[-> hfs];apply RestoredCtorReading.closed_telescope_scope;assumption. }
  destruct(OpenTelescopeReading.fields_scoped _ _ _ _ _ ho(replace_scoped nf ds dt f hnf hc hs))as[hlen[hfields hleaf]].
  split;assumption.
Qed.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem reopened_domains:forall ctx ids ds nf fs leaf t,
  TelescopeRecursiveCalls.LeafPath ctx ids ds nf fs leaf t->forall f dt source target,
  ClosedImages f->SafeImages ds dt f->FreeVariableReplacementReading.FreeImageLaw cval env phi f ds dt source target->
  DomainsRead cval env phi ds dt source target fs(map fvarTypeD(restoredVars f ds dt fs)).
Proof.
  intros ctx ids ds nf fs leaf t hp f dt source target hc hs hl.
  pose proof(leafPath_open _ _ _ _ _ _ _ hp f dt hc)as ho.
  destruct hp as[hpath[hscope hrest]];destruct(path_telescope _ _ _ _ _ hpath)as[he hfs].
  rewrite RestoredFieldPaths.vars_annotations;apply restored_domains_read;[exact hfs|exact hc|exact hs|exact hl|
    apply restoredVars_length|exact(openPisAtFvars_openers _ _ _ _ _ ho)].
Qed.
Theorem reopened_fit:forall ctx ids ds nf fs leaf t,
  TelescopeRecursiveCalls.LeafPath ctx ids ds nf fs leaf t->forall f dt source target,
  ClosedImages f->SafeImages ds dt f->FreeVariableReplacementReading.FreeImageLaw cval env phi f ds dt source target->forall xs,
  HoleMonotonicity.SpineFit cval env phi source(FlatTelescopeAccessibility.readFields ds fs)xs<->
  HoleMonotonicity.SpineFit cval env phi target
    (FlatTelescopeAccessibility.readFields dt(map fvarTypeD(restoredVars f ds dt fs)))xs.
Proof. intros;apply domains_fit;eapply reopened_domains;eassumption. Qed.
End Reading.
End RestoredPathDomains.
Print Assumptions RestoredPathDomains.reopened_fit.
