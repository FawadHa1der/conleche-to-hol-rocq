(** Domain-by-domain transport under the exact simultaneous nested-frame
    substitution. This does not infer domains from equality of Pi values:
    every source domain is obtained by stripping the raw syntax, and its
    reading is transported below the preceding binders. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics LevelCompare BlockParts
  BlockInstall BlockPositivity OpenTyping HoleMono ReplacementReading FreeReplacementReading
  SourcePreservingLevels NestedFrameCrest NestedSubstitutionReading.
Import ListNotations.
Unset Implicit Arguments.
Module NestedTelescopeSubstitution.
Import BlockInstallation BlockPositivity OpenTyping.
Fixpoint closedFields d k fs:=match fs with
  |[]=>[]|a::fs=>closeN d k a::closedFields d(S k)fs end.
Fixpoint FieldsScope d k fs:Prop:=match fs with
  |[]=>True|a::fs=>fvarRange a<=d/\bvarBound a<=k/\FieldsScope d(S k)fs end.
Theorem strip_closed:forall n e d k,
  InductiveBlocks.stripPis n(closeN d k e)=
  option_map(fun q=>(closedFields d k(fst q),closeN d(k+n)(snd q)))(InductiveBlocks.stripPis n e).
Proof.
  induction n;intros e d k.
  - cbn[InductiveBlocks.stripPis closedFields option_map fst snd];rewrite Nat.add_0_r;reflexivity.
  - destruct e;cbn[InductiveBlocks.stripPis closeN];try reflexivity.
    rewrite IHn;destruct(InductiveBlocks.stripPis n e2)as[[fs tail]|];cbn[option_map fst snd closedFields];[|reflexivity].
    replace(S k+n)with(k+S n)by lia;reflexivity.
Qed.
Lemma strip_mkPis:forall fs tail,InductiveBlocks.stripPis(length fs)(InductiveBlocks.mkPis fs tail)=Some(fs,tail).
Proof. induction fs;intros;[reflexivity|cbn[InductiveBlocks.mkPis length InductiveBlocks.stripPis];rewrite IHfs;reflexivity]. Qed.
Theorem canonical_fields:forall a d fs rest,readAt d a=InductiveBlocks.mkPis fs rest->
  exists raw tail,InductiveBlocks.stripPis(length fs)a=Some(raw,tail)/\
    closedFields d 0 raw=fs/\closeN d(length fs)tail=rest.
Proof.
  intros a d fs rest reading;pose proof(strip_closed(length fs)a d 0)as strip.
  fold(readAt d a)in strip;rewrite reading,strip_mkPis in strip.
  destruct(InductiveBlocks.stripPis(length fs)a)as[[raw tail]|]eqn:found;try discriminate.
  inversion strip;exists raw,tail;repeat split;assumption||reflexivity.
Qed.
Theorem strip_scope:forall n e fs tail,InductiveBlocks.stripPis n e=Some(fs,tail)->forall d k,
  fvarRange e<=d->bvarBound e<=k->FieldsScope d k fs.
Proof.
  induction n;intros e fs tail run d k range bound;cbn[InductiveBlocks.stripPis]in run.
  - inversion run;exact I.
  - destruct e;try discriminate;destruct(InductiveBlocks.stripPis n e2)as[[gs z]|]eqn:next;try discriminate.
    inversion run;subst;cbn[FieldsScope];cbn[fvarRange bvarBound]in range,bound;split;[lia|split;[lia|]].
    apply(IHn _ _ _ next);lia.
Qed.
Definition transformed f ks us e:=replaceFVars f(instantiateLevels ks us e).
Theorem strip_transformed:forall n e fs tail,InductiveBlocks.stripPis n e=Some(fs,tail)->forall f ks us,
  InductiveBlocks.stripPis n(transformed f ks us e)=Some(map(transformed f ks us)fs,transformed f ks us tail).
Proof.
  induction n;intros e fs tail run f ks us;cbn[InductiveBlocks.stripPis]in run.
  - inversion run;reflexivity.
  - destruct e;try discriminate;destruct(InductiveBlocks.stripPis n e2)as[[gs z]|]eqn:next;try discriminate.
    inversion run;subst;change(option_map(fun q=>(transformed f ks us e1::fst q,snd q))
      (InductiveBlocks.stripPis n(transformed f ks us e2))=Some(transformed f ks us e1::map(transformed f ks us)gs,transformed f ks us tail)).
    rewrite(IHn _ _ _ next);reflexivity.
Qed.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Hypothesis congruent:forall c psi psi',(forall n,psi n=psi' n)->cval c psi=cval c psi'.
Variables(f:nat->option Expr)(ds dt:nat)(source target:nat->V)(ks:list Name)(us:list Level).
Hypothesis images_closed:forall i h,f i=Some h->bvarBound h=0.
Hypothesis images:FreeVariableReplacementReading.FreeImageLaw cval env phi f ds dt source target.
Theorem fits:forall fs k,FieldsScope ds k fs->forall rho rho',
  WholeApplicationReading.ShiftFrame k rho source->WholeApplicationReading.ShiftFrame k rho' target->
  FreeVariableReplacementReading.BoundFrame k rho rho'->forall xs,
  HoleMonotonicity.SpineFit cval env phi rho'(closedFields dt k(map(transformed f ks us)fs))xs<->
  HoleMonotonicity.SpineFit cval env(UniverseCompare.substFn phi ks us)rho(closedFields ds k fs)xs.
Proof.
  induction fs as[|a fs IH];intros k scope rho rho' frame frame' agree[|x xs];cbn[map closedFields HoleMonotonicity.SpineFit];try tauto.
  destruct scope as[range[bound rest]].
  assert(equal:interp cval env phi rho'(closeN dt k(transformed f ks us a))=
    interp cval env(UniverseCompare.substFn phi ks us)rho(closeN ds k a)).
  { unfold transformed;rewrite(FreeVariableReplacementReading.replaceFVars_read cval env phi f ds dt source target
      images_closed images(instantiateLevels ks us a)k rho rho'
      ltac:(rewrite NestedFrameCrest.levels_range;exact range)
      ltac:(rewrite NestedSubstitutionReading.bounded_levels;exact bound)frame frame' agree).
    rewrite NestedSubstitutionReading.close_levels;apply SourcePreservingLevels.value;exact congruent. }
  rewrite equal;apply and_iff_compat_l;apply IH;[exact rest| | |].
  - apply WholeApplicationReading.shiftFrame_push;exact frame.
  - apply WholeApplicationReading.shiftFrame_push;exact frame'.
  - apply FreeVariableReplacementReading.boundFrame_push;exact agree.
Qed.
Theorem fits_base:forall fs,FieldsScope ds 0 fs->forall xs,
  HoleMonotonicity.SpineFit cval env phi target(closedFields dt 0(map(transformed f ks us)fs))xs<->
  HoleMonotonicity.SpineFit cval env(UniverseCompare.substFn phi ks us)source(closedFields ds 0 fs)xs.
Proof.
  intros fs scoped xs;apply fits;[exact scoped|apply WholeApplicationReading.shiftFrame_zero|
    apply WholeApplicationReading.shiftFrame_zero|intros i bound;lia].
Qed.
End Reading.
End NestedTelescopeSubstitution.
Print Assumptions NestedTelescopeSubstitution.fits_base.
