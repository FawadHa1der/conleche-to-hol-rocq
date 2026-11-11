(** The generated call's reopened telescope has the actual walk's
    domain readings under the parallel substitution valuation. Equality
    is proved domain by domain, including proof-irrelevant Pi domains. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall OpenTyping FlatPosMono
  HoleMono FlatTeleAcc U4Slots RestoredTelescopeReading CallSubstitutionSyntax CallSubstitutionReading.
Import ListNotations.
Unset Implicit Arguments.
Module CallTelescopeReading.
Import BlockInstallation OpenTyping FlatPositivityMono CallSubstitutionSyntax.
Lemma fields_nth:forall fs d,ConstructorU4Slots.FieldsScoped d fs->forall j a,
  nth_error fs j=Some a->Scoped(d+j)a.
Proof.
  induction fs as[|a fs IH];intros d scoped[|j]e found;try discriminate.
  - inversion found;subst;rewrite Nat.add_0_r;exact(proj1 scoped).
  - replace(d+S j)with(S d+j)by lia;exact(IH(S d)(proj2 scoped)j e found).
Qed.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem indexed_domains:forall fs ws ds dt source target,length fs=length ws->
  (forall j a b prior,nth_error fs j=Some a->nth_error ws j=Some b->length prior=j->
    interp cval env phi(HoleMonotonicity.consList prior target)(readAt(dt+j)b)=
    interp cval env phi(HoleMonotonicity.consList prior source)(readAt(ds+j)a))->
  RestoredTelescopeReading.DomainsRead cval env phi ds dt source target fs ws.
Proof.
  induction fs as[|a fs IH];intros[|b ws]ds dt source target count reads;try discriminate;[exact I|].
  split.
  - pose proof(reads 0 a b[]eq_refl eq_refl eq_refl)as head;rewrite !Nat.add_0_r in head;exact head.
  - intro v;apply IH;[cbn[length]in count;lia|].
    intros j x y prior left right size;pose proof(reads(S j)x y(v::prior)left right ltac:(cbn[length];lia))as equal.
    cbn[HoleMonotonicity.consList]in equal;replace(dt+S j)with(S dt+j)in equal by lia;
      replace(ds+S j)with(S ds+j)in equal by lia;exact equal.
Qed.
Theorem substituted_domains:forall fs ws b D s,
  ConstructorU4Slots.FieldsScoped b fs->(forall i,i<b->Scoped D(s i))->length fs=length ws->
  (forall j a w,nth_error fs j=Some a->nth_error ws j=Some w->ErasedEq w(substFvars b D s a))->forall target,
  RestoredTelescopeReading.DomainsRead cval env phi b D
    (CallSubstitutionReading.frame cval env phi b D s target)target fs ws.
Proof.
  intros fs ws b D s scoped safe count tied target;apply indexed_domains;[exact count|].
  intros j a w prior left right size;destruct(fields_nth fs b scoped j a left)as[range bound].
  rewrite <-size;apply CallSubstitutionReading.erased_substituted;[exact safe|lia|exact bound|exact(tied j a w left right)].
Qed.
Theorem fitted:forall fs ws b D s,
  ConstructorU4Slots.FieldsScoped b fs->(forall i,i<b->Scoped D(s i))->length fs=length ws->
  (forall j a w,nth_error fs j=Some a->nth_error ws j=Some w->ErasedEq w(substFvars b D s a))->forall target ys,
  HoleMonotonicity.SpineFit cval env phi target(FlatTelescopeAccessibility.readFields D ws)ys<->
  HoleMonotonicity.SpineFit cval env phi(CallSubstitutionReading.frame cval env phi b D s target)
    (FlatTelescopeAccessibility.readFields b fs)ys.
Proof.
  intros fs ws b D s scoped safe count tied target ys;symmetry.
  apply RestoredTelescopeReading.domains_fit;exact(substituted_domains fs ws b D s scoped safe count tied target).
Qed.
End Reading.
End CallTelescopeReading.
Print Assumptions CallTelescopeReading.substituted_domains.
Print Assumptions CallTelescopeReading.fitted.
