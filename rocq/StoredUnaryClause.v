(** BasisLfp.lfp0_clause: lift a concrete unary fibre presentation to the
    stored tuple clause. Accessibility is lifted from actual field fits;
    the leaf equation follows from leastness, rather than being assumed
    as a fixed-point equation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  Family Tuple Access TupleTower HoleMono HoleFrame SpineModel StoredLfpDatum StoredUnaryFamily.
Import ListNotations.
Unset Implicit Arguments.
Module StoredUnaryClause.
Module D:=StoredLfpDatum.
Module U:=StoredUnaryFamily.
Section Unary.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(name:Name)(level:(Name->nat)->nat)(fibre:V->V)(injection:nat->list V->V)
  (count:nat)(ctor:nat->Name)(fields:nat->list Expr).
Local Abbreviation d:=(U.datum C M name level fibre injection count ctor fields).
Variable fits:V->nat->list V->Prop.
Hypothesis holes:forall psi rho S j fs,fits S j fs<->j<count /\
  HoleMonotonicity.SpineFit(D.frozenValues d)(D.frozenEnv d)psi(push S rho)(fields j)fs.
Lemma hole_fit:forall psi rho X t c j fs,D.Fits C M H d psi rho X t c j fs<->
  fits(P.app C M(X 0)(P.pt C M))j fs.
Proof.
  intros psi rho X t c j fs;unfold D.Fits;rewrite(U.frame C M H).
  rewrite(holes psi rho (P.app C M(X 0)(P.pt C M)) j fs);split.
  - intros[hj[hs _]];split;[exact hj|exact hs].
  - intros[hj hs];split;[exact hj|split;[exact hs|intros l hl;change(l<0)in hl;lia]].
Qed.
Theorem clause:forall(acval:Name->(Name->nat)->V)(value:(Name->nat)->V),
  (forall psi S,P.mem C S(Families.strictU C M(level psi))->P.mem C(fibre S)(Families.strictU C M(level psi)))->
  (forall S x,P.mem C x(fibre S)<->exists j fs,fits S j fs /\x=injection j fs)->
  (forall psi,P.mem C(value psi)(Families.strictU C M(level psi)))->
  (forall psi,Families.Subset C(fibre(value psi))(value psi))->
  (forall psi S,P.mem C S(Families.strictU C M(level psi))->Families.Subset C(fibre S)S->Families.Subset C(value psi)S)->
  (forall psi,acval name psi=value psi)->
  (forall psi,level psi=0->forall j fs,injection j fs=P.pt C M)->
  (forall psi,level psi<>0->forall j fs j' fs',j<count->j'<count->length fs=length(fields j)->
    length fs'=length(fields j')->injection j fs=injection j' fs'->j=j' /\fs=fs')->
  (forall psi,level psi<>0->forall j fs,injection j fs<>P.pt C M)->
  (forall j,j<count->forall psi rho fs,
    HoleMonotonicity.SpineFit(D.frozenValues d)(D.frozenEnv d)psi(push(value psi)rho)(fields j)fs->
    SpineModel.apps(acval(ctor j)psi)fs=injection j fs)->
  (forall psi rho S,level psi<>0->P.mem C S(Families.strictU C M(level psi))->
    forall j,j<count->D.FieldsOk C M H d(level psi)psi(push S rho)(fields j))->
  (forall psi,exists A,(level psi<>0->P.mem C A(P.tg C M(level psi))) /\
    forall S j fs,fits S j fs->exists B(g:V->V),Families.Subset C B A /\
      (forall b,P.mem C b B->P.mem C(g b)S) /\
      forall S',(forall b,P.mem C b B->P.mem C(g b)S')->fits S' j fs)->
  D.Clause C M H d acval.
Proof.
  intros acval value hmaps hfibre hv hc hleast hleaf hzero hinj hne hctor hfok hacc.
  assert(hcarrier:forall psi rho,P.app C M(D.carrier C M H d psi rho 0)(P.pt C M)=value psi).
  { intros;apply(U.carrier C M H);[apply hv|apply hc|apply hleast]. }
  constructor.
  - cbn[D.members D.width U.datum];lia.
  - intros;split;exact I.
  - intros psi rho hs X hX c hcm.
    change(P.mem C(Families.famOf C M(fun _=>fibre(P.app C M(X 0)(P.pt C M)))(P.unit C M))
      (Families.famSpace C M(level psi)(P.unit C M))).
    apply(Families.famOf_mem_famSpace C M H);intros;apply hmaps.
    exact(Families.famSpace_app C M H(level psi)(D.indices C M H d psi rho 0)(X 0)(P.pt C M)
      (hX 0 ltac:(lia))(U.point_index C M H name level fibre injection count ctor fields psi rho 0)).
  - intros psi rho hs;destruct(hacc psi)as[A[hA hF]];exists A;split;[exact hA|].
    intros X hX c hcm t j fs hf;apply hole_fit in hf.
    destruct(hF _ j fs hf)as[B[g[hB[hg hstable]]]].
    exists B,(fun b=>(0,(P.pt C M,g b)));split;[exact hB|split].
    + intros b hb;split;[cbn;lia|split;[apply(U.point_index C M H)|exact(hg b hb)]].
    + intros X' hX' hb;apply hole_fit;apply hstable;intros b hbb;exact(proj2(proj2(hb b hbb))).
  - intros psi rho hs X hX c hcm t ht x.
    rewrite(U.indices C M H)in ht;apply(P.mem_sing H)in ht;subst t.
    rewrite(U.operator_app C M H),hfibre;split.
    + intros[j[fs[hfit he]]];exists j,fs;split;[apply hole_fit;exact hfit|exact he].
    + intros[j[fs[hfit he]]];exists j,fs;split;[apply hole_fit in hfit;exact hfit|exact he].
  - intros m hm psi rho ps is hp hi.
    assert(hm0:m=0)by(cbn[D.members U.datum]in hm;lia);subst m.
    cbn[D.params D.indexFields U.datum]in hp,hi.
    destruct ps as[|a ps];[|contradiction];destruct is as[|i is];[|contradiction].
    change(acval name psi=P.app C M(D.carrier C M H d psi rho 0)(P.pt C M)).
    rewrite hcarrier;apply hleaf.
  - intros psi hz c j fs;apply(hzero psi hz).
  - intros psi hw c hcm j fs j' fs' hj hj' hl hl' he;exact(hinj psi hw j fs j' fs' hj hj' hl hl' he).
  - intros c hcm j psi rho ps fs t hp ht hf.
    cbn[D.params U.datum]in hp;destruct ps as[|a ps];[|contradiction].
    destruct hf as[hj[hsp hres]].
    rewrite(U.frame C M H)in hsp;cbn[HoleMonotonicity.consList]in hsp;rewrite hcarrier in hsp.
    change(SpineModel.apps(acval(ctor j)psi)fs=injection j fs);exact(hctor j hj psi rho fs hsp).
  - intros;reflexivity.
  - intros;assumption.
  - intros;assumption.
  - intros psi rho hs c hcm j hj fs hsp;exact I.
  - intros psi hw c j fs;exact(hne psi hw j fs).
  - intros;reflexivity.
  - intros psi rho hs hw X hX c hcm j hj;rewrite(U.frame C M H);apply hfok;[exact hw| |exact hj].
    exact(Families.famSpace_app C M H(level psi)(D.indices C M H d psi rho 0)(X 0)(P.pt C M)
      (hX 0 ltac:(lia))(U.point_index C M H name level fibre injection count ctor fields psi rho 0)).
Qed.
End Unary.
End StoredUnaryClause.
Print Assumptions StoredUnaryClause.clause.
