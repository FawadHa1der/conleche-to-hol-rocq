(** Finite assembly of actual reached-constructor supports. Bounds are
    evaluated at an arbitrary empty candidate solely to select a common
    expression; finite parameter invariance proves that this choice does
    not affect any supported fit. No function-choice principle is used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Syntax Denotes Semantics
  BlockPositivity NestedPosDeriv HoleMono HoleAcc NestedHolePositions AccessGroups StoredJointAccess
  StoredJointSupport StoredGroupSupport StoredLfpDatum StoredGroupValues FiniteUniformBounds
  TelescopeMaskedBounds NestedParameterFrame.
Import ListNotations.
Unset Implicit Arguments.
Module NestedFiniteConstructorSupports.
Import BlockPositivity.
Section Supports.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(ctx:NestCtx)(datum:StoredLfpDatum.Data V)(prog:list NestHole)(us:list Level)(ds:list Expr)
  (grp:list(Name*Expr))(psi:Name->nat)(parameters:(nat->V)->nat->V)(r:@HoleMonotonicity.FrameRel V).
Local Abbreviation hi:=(hiAt ctx(length prog)).
Local Abbreviation w:=(StoredLfpDatum.level datum psi).
Local Abbreviation mixed:=(StoredJointAccess.mixed C M H datum psi parameters(fun m=>m<StoredLfpDatum.members datum)).
Local Abbreviation frame:=(StoredGroupSupport.frame C M H datum grp psi parameters).
Local Abbreviation q:=(NestedHolePositions.Q ctx(rev(NestedPositivity.grpNews us ds hi grp)++prog)(hi+length grp)).
Definition Same:=(fun rho rho':nat->V=>forall i,TelescopeMaskedBounds.ParamPos hi(ctxNumParams ctx)i->rho i=rho' i).
Definition Valid rho:=exists rho0,r rho rho0.
Definition Ctor(c j:nat)(bound:(nat->V)->V):=forall rho rho0,r rho rho0->forall X,
  Tuples.InTupleSpace C M w(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum psi(parameters rho))X->
  forall t xs,StoredLfpDatum.Fits C M H datum psi(parameters rho)(mixed rho X)t c j xs->
  exists B(g:V->HoleAccessibility.Occ),Families.Subset C B(bound rho)/\
    (forall b,P.mem C b B->HoleAccessibility.Adm q(g b)/\HoleAccessibility.Holds C M H(frame rho X)(g b))/\
    forall rho' Y,r rho rho'->
      Tuples.InTupleSpace C M w(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum psi(parameters rho'))Y->
      (forall b,P.mem C b B->HoleAccessibility.Holds C M H(frame rho' Y)(g b))->
      StoredLfpDatum.Fits C M H datum psi(parameters rho')(mixed rho' Y)t c j xs.
Definition FrameCtor c j:=exists TB,
  (forall rho,HoleAccessibility.SmallAt C M w(TB rho))/\
  (forall rho rho',(forall i,TelescopeMaskedBounds.ParamPos(hi+length grp)(ctxNumParams ctx)i->rho i=rho' i)->TB rho=TB rho')/\
  forall rho rho0,r rho rho0->forall X,
    Tuples.InTupleSpace C M w(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum psi(parameters rho))X->
    forall t xs,StoredLfpDatum.Fits C M H datum psi(parameters rho)(mixed rho X)t c j xs->
    exists B(g:V->HoleAccessibility.Occ),Families.Subset C B(TB(frame rho X))/\
      (forall b,P.mem C b B->HoleAccessibility.Adm q(g b)/\HoleAccessibility.Holds C M H(frame rho X)(g b))/\
      forall rho' Y,r rho rho'->
        Tuples.InTupleSpace C M w(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum psi(parameters rho'))Y->
        (forall b,P.mem C b B->HoleAccessibility.Holds C M H(frame rho' Y)(g b))->
        StoredLfpDatum.Fits C M H datum psi(parameters rho')(mixed rho' Y)t c j xs.
Lemma frame_params:forall rho rho' X Y,Same rho rho'->forall i,
  TelescopeMaskedBounds.ParamPos(hi+length grp)(ctxNumParams ctx)i->frame rho X i=frame rho' Y i.
Proof.
  intros rho rho' X Y agree;unfold StoredGroupSupport.frame.
  rewrite <-(StoredGroupValues.length_values C M H datum psi grp(parameters rho)X).
  apply NestedParameterFrame.cons.
  - unfold hiAt;lia.
  - rewrite!StoredGroupValues.length_values;reflexivity.
  - exact agree.
Qed.
Theorem from_frame:forall c j,FrameCtor c j->exists A,
  FiniteUniformBounds.Small C M w A/\FiniteUniformBounds.Invariant Same A/\Ctor c j A.
Proof.
  intros c j[TB[small[uniform supports]]].
  exists(fun rho=>TB(frame rho(fun _=>P.empty C M)));split;[intros rho;apply small|split].
  - intros rho rho' agree;apply uniform;apply frame_params;exact agree.
  - intros rho rho0 rel X typed t xs fit.
    destruct(supports rho rho0 rel X typed t xs fit)as[B[g[bounded[items keep]]]].
    exists B,g;split;[|exact(conj items keep)].
    intros b member;pose proof(bounded b member)as inside.
    assert(equal:TB(frame rho X)=TB(frame rho(fun _=>P.empty C M))).
    { apply uniform;apply frame_params;intros i selected;reflexivity. }
    rewrite <-equal;exact inside.
Qed.
Lemma enlarge:forall c j A B,(forall rho,Families.Subset C(A rho)(B rho))->Ctor c j A->Ctor c j B.
Proof.
  intros c j A B included supports rho rho0 rel X typed t xs fit.
  destruct(supports rho rho0 rel X typed t xs fit)as[S[g[bounded rest]]].
  exists S,g;split;[intros b member;apply included;apply bounded;exact member|exact rest].
Qed.
Definition entries:=flat_map(fun c=>map(fun j=>(c,j))(seq 0(StoredLfpDatum.constructorCount datum c)))
  (seq 0(StoredLfpDatum.members datum)).
Lemma in_entries:forall c j,In(c,j)entries<->c<StoredLfpDatum.members datum/\j<StoredLfpDatum.constructorCount datum c.
Proof.
  intros c j;unfold entries;rewrite in_flat_map;split.
  - intros[k[member selected]];apply in_seq in member;apply in_map_iff in selected as[i[equal selected]].
    inversion equal;subst k i;apply in_seq in selected;lia.
  - intros[member ctor];exists c;split;[apply in_seq;lia|apply in_map;apply in_seq;lia].
Qed.
Theorem collect:(forall c j,c<StoredLfpDatum.members datum->j<StoredLfpDatum.constructorCount datum c->FrameCtor c j)->
  exists A,(forall rho,HoleAccessibility.SmallAt C M w(A rho))/\
    (forall rho rho',Same rho rho'->A rho=A rho')/\
    StoredJointSupport.Raw C M H ctx datum prog us ds grp psi parameters Valid r A.
Proof.
  intro supports.
  destruct(FiniteUniformBounds.collect C M H w Same(fun p A=>Ctor(fst p)(snd p)A)
    ltac:(intros[c j]A B included supported;exact(enlarge c j A B included supported))entries
    ltac:(intros[c j]selected;apply in_entries in selected as[member ctor];exact(from_frame c j(supports c j member ctor))))
    as[A[small[invariant all]]].
  exists A;split;[exact small|split;[exact invariant|]].
  intros rho X[rho0 rel]typed c cwidth member t index j xs fit.
  destruct(all(c,j)(proj2(in_entries c j)(conj member(proj1 fit)))rho rho0 rel X typed t xs fit)
    as[B[g[bounded[items keep]]]].
  exists B,g;split;[exact bounded|split;[exact items|]].
  intros rho' Y related valid candidate held;exact(keep rho' Y related candidate held).
Qed.
End Supports.
End NestedFiniteConstructorSupports.
Print Assumptions NestedFiniteConstructorSupports.collect.
