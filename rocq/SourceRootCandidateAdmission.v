(** A candidate tuple supplies node zero's new member hypotheses. Its
    stored hole frame agrees outside the member interval; failed index
    applications retain the true carrier fallback required by Val. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockPositivity
  HoleMono Tuple FlatFieldTelescope CtorReturn NestedPosDeriv StoredLfpDatum StoredIndexedFrame StoredHoleAdmission TelescopeAgreement
  SourcePosTree SourceRootValuation SourceNodeValuation SourceNodeAdmissible SourceStackBindings SourceVariableBindings NestedRec.
Import ListNotations.
Unset Implicit Arguments.
Module SourceRootCandidateAdmission.
Import BlockPositivity.
Section Root.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(ctx:NestCtx)(own:StoredLfpDatum.Data V)
  (blocks:list(StoredLfpDatum.Data V))(ns:list NestedPositivity.PosTree)
  (phi:Name->nat)(base:nat->V)(xs:list V)(root:list Expr).
Local Abbreviation params:=(SourceRootValuation.parameters ctx base xs).
Local Abbreviation actual:=(SourceNodeValuation.trueVal C M H cval env phi ctx base xs []).
Hypothesis members:StoredLfpDatum.members own=length(ctxNames ctx).
Hypothesis width:StoredLfpDatum.members own<=StoredLfpDatum.width own.
Hypothesis arities:forall m,m<length(ctxNames ctx)->length(StoredLfpDatum.indexFields own m phi)=nth m(ctxNumIndices ctx)0.
Hypothesis true_holes:forall m,m<length(ctxNames ctx)->
  actual(hiAt ctx 0-1-(ctxNumParams ctx+m))=
    StoredLfpDatum.holeValue C M H own phi params(StoredLfpDatum.carrier C M H own phi params)m.
Theorem checked:forall owner G Y,
  Tuples.InTupleSpace C M(StoredLfpDatum.level own phi)(StoredLfpDatum.width own)
    (StoredLfpDatum.indices C M H own phi params)Y->
  Sat cval env phi(SourceVariableBindings.ContextOf root)(StoredLfpDatum.frame C M H own phi params Y)->
  SourceNodeAdmissible.Val C M H cval env ctx own blocks ns phi base xs root owner
    (NestedRecursion.addOwn C M G 0(StoredLfpDatum.width own)(StoredLfpDatum.indices C M H own phi params)Y)[]
    (StoredLfpDatum.frame C M H own phi params Y).
Proof.
  intros owner G Y typed satisfied;constructor.
  - rewrite SourceStackBindings.empty;exact satisfied.
  - intros i outside.
    assert(high:length(ctxNames ctx)<=i).
    { unfold HoleMonotonicity.closedHoles,hiAt in outside;cbn[length]in outside;lia. }
    unfold StoredLfpDatum.frame;rewrite StoredIndexedFrame.sequence,members.
    assert(low:(i<?length(ctxNames ctx))=false)by(apply Nat.ltb_ge;exact high).
    rewrite low;unfold SourceNodeValuation.trueVal,SourceNodeValuation.values.
    rewrite <-FlatFieldTelescope.consList_append.
    rewrite ConstructorReturnReading.consList_high.
    + unfold SourceNodeValuation.holeValues;rewrite length_map,length_seq.
      replace(hiAt ctx(length[])-ctxNumParams ctx)with(length(ctxNames ctx))by(unfold hiAt;cbn;lia).
      reflexivity.
    + unfold SourceNodeValuation.holeValues;rewrite length_map,length_seq;unfold hiAt;cbn;lia.
  - intros m bound is size y element.
    assert(coordinate:hiAt ctx 0-1-(ctxNumParams ctx+m)=length(ctxNames ctx)-1-m)by(unfold hiAt;cbn;lia).
    cbn[length]in element;rewrite coordinate in element;unfold StoredLfpDatum.frame in element;rewrite StoredIndexedFrame.sequence,members in element.
    assert(low:(length(ctxNames ctx)-1-m<?length(ctxNames ctx))=true)by(apply Nat.ltb_lt;lia).
    rewrite low in element;replace(length(ctxNames ctx)-1-(length(ctxNames ctx)-1-m))with m in element by lia.
    assert(domains:TelescopeAgreement.Equal C M H(StoredLfpDatum.frozenValues own)(StoredLfpDatum.frozenEnv own)
      phi params params(StoredLfpDatum.indexFields own m phi)).
    { assert(reflexive:forall fields rho,TelescopeAgreement.Equal C M H(StoredLfpDatum.frozenValues own)
        (StoredLfpDatum.frozenEnv own)phi rho rho fields).
      { induction fields;intro rho;[exact I|split;[reflexivity|intro x;apply IHfields]]. }
      apply reflexive. }
    destruct(StoredHoleAdmission.checked C M H own phi params params Y 0 G m is
      ltac:(rewrite <-members in bound;lia)typed domains ltac:(rewrite arities by exact bound;exact size)y element)as[good off].
    split;[exact good|intro nofit;rewrite true_holes by exact bound;exact(off nofit)].
  - intros i h found;destruct i;discriminate.
Qed.
End Root.
End SourceRootCandidateAdmission.
Print Assumptions SourceRootCandidateAdmission.checked.
