(** Each fitted retained field has the actual raw field derivation,
    satisfying source annotations and membership in its original domain.
    Its visit roots retain their direct positions in the executed telescope. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono FlatTeleAcc FieldInvariants CtorReturn
  NestedPosDeriv NestedTelescopeLengths SourcePosTree SourceClaims SourceFramedReading SourceNestedReading SourceNestedTelescope.
Import ListNotations.
Unset Implicit Arguments.
Module SourceFieldRootVisits.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono NestedPositivity.
Definition Included(small large:list PosTree):=forall t,In t small->In t large.
Lemma left:forall small large,Included small(small++large).
Proof. intros small large t member;apply in_or_app;left;exact member. Qed.
Lemma right:forall small large,Included large(small++large).
Proof. intros small large t member;apply in_or_app;right;exact member. Qed.
Theorem forest:forall small large,Included small large->forall t,
  In t(SourcePosTree.forest small)->In t(SourcePosTree.forest large).
Proof.
  intros small large included t inside;apply SourcePosTree.in_forest in inside as[r[member reached]].
  apply SourcePosTree.in_forest;exists r;split;[exact(included r member)|exact reached].
Qed.
Section Fields.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx).
Local Abbreviation cv:=(em_cval model).
Local Abbreviation At:=(SourceFramedReading.At env model phi).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Definition Selected j trees:=match j with
  |tele prog base nf offset cur kinds fields res=>forall rho,At rho(base+offset)cur->forall xs,
    HoleMonotonicity.SpineFit cv env phi rho(FlatTelescopeAccessibility.readFields(base+offset)fields)xs->
    forall i nd v,nth_error fields i=Some nd->nth_error xs i=Some v->exists input kind visits,
      nth_error kinds i=Some kind /\PosD ops env ctx(field prog(base+offset+i)0 input kind nd)visits /\
      Included visits trees /\
      At(HoleMonotonicity.consList(firstn i xs)rho)(base+offset+i)input /\
      v ∈ˢ interp cv env phi(HoleMonotonicity.consList(firstn i xs)rho)(readAt(base+offset+i)input)
  |_=>True end.
Theorem selected:forall j trees,PosD ops env ctx j trees->Selected j trees.
Proof.
  intros j trees deriv;induction deriv;cbn[Selected];try exact I.
  - intros rho typed xs fit i nd v impossible;destruct i;discriminate.
  - intros rho typed[|x xs]fit i out v chosen value;
      cbn[FlatTelescopeAccessibility.readFields HoleMonotonicity.SpineFit]in fit;[contradiction|].
    destruct fit as[element tail].
    pose proof(SourceNestedTelescope.domain C M H env model phi rho(base+j)a b typed)as domain.
    pose proof(proj2(SourceNestedReading.reading env model phi ops normal ctx _ _ deriv1 rho domain))as equal.
    change(x ∈ˢ interp cv env phi rho(readAt(base+j)nd))in element.
    assert(raw:x ∈ˢ interp cv env phi rho(readAt(base+j)a)).
    { rewrite equal;exact element. }
    destruct i as[|i];cbn[nth_error]in chosen,value.
    + inversion chosen;inversion value;subst out v;exists a,kind,ts.
      split;[reflexivity|split;[rewrite Nat.add_0_r;exact deriv1|split;[apply left|]]].
      cbn[firstn HoleMonotonicity.consList];rewrite Nat.add_0_r;exact(conj domain raw).
    + pose proof(SourceFramedReading.at_open env model phi rho(base+j)a b x typed raw)as opened.
      replace(S(base+j))with(base+S j)in opened,tail by lia.
      destruct(IHderiv2(push x rho)opened xs tail i out v chosen value)
        as[input[tag[visits[kindFound[fieldRun[inside[fieldType member]]]]]]].
      exists input,tag,visits;split;[exact kindFound|split].
      * replace(base+j+S i)with(base+S j+i)by lia;exact fieldRun.
      * split;[intros t intree;apply right;exact(inside t intree)|].
        cbn[firstn HoleMonotonicity.consList];replace(base+j+S i)with(base+S j+i)by lia;exact(conj fieldType member).
Qed.
Theorem field:forall prog base nf crest kinds fields res trees,
  PosD ops env ctx(tele prog base nf 0 crest kinds fields res)trees->forall rho,
  At rho base crest->forall xs,
  HoleMonotonicity.SpineFit cv env phi rho(FlatTelescopeAccessibility.readFields base fields)xs->forall i,i<nf->
  exists nd input kind visits,nth_error fields i=Some nd /\nth_error kinds i=Some kind /\
    PosD ops env ctx(NestedPositivity.field prog(base+i)0 input kind nd)visits /\Included visits trees /\
    At(HoleMonotonicity.consList(firstn i xs)rho)(base+i)input /\
    nth i xs(P.pt C M) ∈ˢ interp cv env phi(HoleMonotonicity.consList(firstn i xs)rho)(readAt(base+i)input).
Proof.
  intros prog base nf crest kinds fields res trees deriv rho typed xs fit i bound.
  pose proof(NestedTelescopeLengths.lengths ops env ctx _ _ deriv)as lengths;cbn[NestedTelescopeLengths.Lengths]in lengths.
  assert(fieldFound:exists nd,nth_error fields i=Some nd).
  { destruct(nth_error fields i)as[nd|]eqn:found;[exists nd;reflexivity|apply nth_error_None in found;lia]. }
  destruct fieldFound as[nd chosen].
  pose proof(ConstructorReturnReading.spineFit_length V ST cv env phi _ _ _ fit)as size.
  rewrite ConstructorFieldInvariants.readFields_length in size.
  assert(value:nth_error xs i=Some(nth i xs(P.pt C M)))by(apply nth_error_nth';lia).
  pose proof(selected _ _ deriv)as visit;cbn[Selected]in visit;rewrite Nat.add_0_r in visit.
  destruct(visit rho typed xs fit i nd _ chosen value)as[input[kind[visits[kindFound[run[inside[type member]]]]]]].
  exists nd,input,kind,visits;repeat split;assumption.
Qed.
End Fields.
End SourceFieldRootVisits.
Print Assumptions SourceFieldRootVisits.field.
