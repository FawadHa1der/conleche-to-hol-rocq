(** Extract actual uniform field bounds from the nested telescope
    induction. The U4 guard is applied to retained normal domains, so
    bounds may ignore earlier nonordinary fields without reading raw
    redexes that still mention those fields. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenTyping HoleMono HoleAcc FlatPosMono TeleAcc FlatTeleAcc FieldWalkFacts U4Slots FieldInvariants
  NestedAccMotive NestedTelescopeAcc.
Import ListNotations.
Unset Implicit Arguments.
Module NestedTelescopeBounds.
Import BlockInstallation BlockPositivity OpenTyping.
Section Bounds.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ctx:NestCtx)(w:nat).
Local Abbreviation cval:=(em_cval model).
Definition Invariants prog d fields(af:nat->(nat->V)->V):=
  (forall i nf,nth_error fields i=Some nf->NestedAccMotive.Invariant ctx prog(d+i)nf(af i))/\
  (forall i,length fields<=i->forall rho,af i rho=P.empty C M).
Theorem extract:forall fields prog d q r,NestedTelescopeAcc.Steps C M H env model phi ctx w prog d fields q r->
  FlatTelescopeAccessibility.FieldsBoundOn C M H cval env phi w r(FlatTelescopeAccessibility.readFields d fields)->
  exists af,Invariants prog d fields af/\(forall i rho,HoleAccessibility.SmallAt C M w(af i rho))/\
    TelescopeAccessibility.TeleAccP C M H cval env phi w af 0 q r(FlatTelescopeAccessibility.readFields d fields).
Proof.
  induction fields as[|nf fields ih];intros prog d q r steps domains.
  - exists(fun _ _=>P.empty C M);split;[split;[intros[|i]out impossible;discriminate|reflexivity]|].
    split;[intros i rho positive;apply(Families.empty_mem_tg C M H)|exact I].
  - destruct steps as[B[access[small[invariant steps]]]].
    destruct(ih prog(S d)(HoleAccessibility.shiftQ q)(HoleAccessibility.underBoth C M H cval env phi r(readAt d nf))steps
      (FlatTelescopeAccessibility.fieldsBoundOn_tail C M H cval env phi w r(readAt d nf)
        (FlatTelescopeAccessibility.readFields(S d)fields)domains))as[af[[invariants outside][sizes telescope]]].
    exists(fun i=>match i with 0=>B|S i=>af i end);split.
    + split.
      * intros[|i]out found;cbn[nth_error]in found;cbn.
        -- inversion found;subst out;rewrite Nat.add_0_r;exact invariant.
        -- replace(d+S i)with(S d+i)by lia;exact(invariants i out found).
      * intros[|i]count rho;cbn[length]in count;[lia|apply outside;lia].
    + split;[intros[|i]rho;[apply small|apply sizes]|].
      split;[exact access|split;[intros rho rho0 rel;apply small|split]].
      * intros rho rho0 rel positive;exact(proj1(domains rho rho0 rel positive)).
      * eapply FlatTelescopeAccessibility.teleAccP_reindex;[|exact telescope].
        intros i rho;reflexivity.
Qed.
Theorem uniform:forall prog fields kinds res af,
  Invariants prog(hiAt ctx(length prog))fields af->
  ConstructorU4Slots.FieldsScoped(hiAt ctx(length prog))fields->
  fvarRange res<=hiAt ctx(length prog)+length fields->
  ConstructorFieldWalk.U4 kinds(length fields)(closeTelescope fields(hiAt ctx(length prog))res)->
  forall l rho rho',TelescopeAccessibility.TAgr(hiAt ctx(length prog)-ctxNumParams ctx)
    (ConstructorFieldInvariants.ordOf kinds)l rho rho'->af l rho=af l rho'.
Proof.
  intros prog fields kinds res af[invariant outside]scope res_scope unused l rho rho' agree.
  destruct(Nat.lt_ge_cases l(length fields))as[inside|out].
  - destruct(nth_error fields l)as[nf|]eqn:selected;[|apply nth_error_None in selected;lia].
    apply(invariant l nf selected(ConstructorFieldInvariants.Ignored kinds l)).
    + exact(ConstructorFieldInvariants.u4_ignored fields(hiAt ctx(length prog))res kinds(length fields)l nf
        scope res_scope eq_refl unused selected).
    + intros i scoped_parameter parameter;apply(proj2(agree i));unfold hiAt in *;lia.
    + assert(hi:hiAt ctx(length prog)=ctxNumParams ctx+(hiAt ctx(length prog)-ctxNumParams ctx))by(unfold hiAt;lia).
      rewrite hi;apply ConstructorFieldInvariants.tagr_agrees;exact agree.
  - rewrite!outside by exact out;reflexivity.
Qed.
End Bounds.
End NestedTelescopeBounds.
Print Assumptions NestedTelescopeBounds.extract.
Print Assumptions NestedTelescopeBounds.uniform.
