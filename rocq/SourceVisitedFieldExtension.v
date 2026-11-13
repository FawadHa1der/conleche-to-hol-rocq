(** An executed constructor telescope supplies its retained field readings
    in the constructor-stage model. Its source derivation and source services
    remain in the former-stage environment in which they actually ran. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono FlatTeleAcc FieldInvariants
  NestedPosDeriv SourceClaims SourceFramedReading SourceNestedTelescope SourceRawTelescope
  SourceModelExtension SourceTypedModelExtension.
Import ListNotations.
Unset Implicit Arguments.
Module SourceVisitedFieldExtension.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono NestedPositivity.
Section Extension.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(next:Env)(nextval:Name->(Name->nat)->V)
  (phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx).
Local Abbreviation cv:=(em_cval model).
Hypothesis growth:SourceModelExtension.Holds env cv next nextval.
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Theorem good:forall prog base nf crest kinds fields res trees,
  PosD ops env ctx(tele prog base nf 0 crest kinds fields res)trees->forall rho,
  SourceFramedReading.At env model phi rho base crest->
  SourceRawTelescope.Good cv env phi(FlatTelescopeAccessibility.readFields base fields)rho.
Proof.
  intros prog base nf crest kinds fields res trees run rho typed.
  pose proof(SourceNestedTelescope.good C M H env model phi ops ctx normal _ _ run)as checked.
  cbn[SourceNestedTelescope.GoodFields]in checked;rewrite Nat.add_0_r in checked;exact(checked rho typed).
Qed.
Theorem fit:forall prog base nf crest kinds fields res trees,
  PosD ops env ctx(tele prog base nf 0 crest kinds fields res)trees->forall rho,
  SourceFramedReading.At env model phi rho base crest->forall xs,
  HoleMonotonicity.SpineFit cv env phi rho(FlatTelescopeAccessibility.readFields base fields)xs<->
  HoleMonotonicity.SpineFit nextval next phi rho(FlatTelescopeAccessibility.readFields base fields)xs.
Proof.
  intros;apply(SourceTypedModelExtension.fit env next cv nextval growth);eapply good;eassumption.
Qed.
Theorem retained:forall prog base nf crest kinds fields res trees,
  PosD ops env ctx(tele prog base nf 0 crest kinds fields res)trees->forall rho,
  SourceFramedReading.At env model phi rho base crest->forall xs,
  HoleMonotonicity.SpineFit nextval next phi rho(FlatTelescopeAccessibility.readFields base fields)xs->
  forall i field x,nth_error fields i=Some field->nth_error xs i=Some x->
  let frame:=HoleMonotonicity.consList(firstn i xs)rho in
  TypeAt nextval next phi frame(base+i)field /\
  x ∈ˢ interp nextval next phi frame(readAt(base+i)field) /\
  interp nextval next phi frame(readAt(base+i)field)=interp cv env phi frame(readAt(base+i)field).
Proof.
  intros prog base nf crest kinds fields res trees run rho typed xs fitted i field x chosen value frame.
  pose proof(good _ _ _ _ _ _ _ _ run rho typed)as checked.
  pose proof(proj2(SourceTypedModelExtension.fit env next cv nextval growth phi _ rho checked xs)fitted)as old_fit.
  destruct(SourceTypedModelExtension.selected env next cv nextval growth phi _ rho xs checked old_fit i(readAt(base+i)field)x
    (ConstructorFieldInvariants.readFields_nth fields base i field chosen)value)as[denoted[graded[inside equal]]].
  exact(conj(conj denoted graded)(conj inside equal)).
Qed.
End Extension.
End SourceVisitedFieldExtension.
Print Assumptions SourceVisitedFieldExtension.retained.
