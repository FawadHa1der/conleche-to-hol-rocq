(** The complete source node-admission predicate. Besides satisfaction
    and agreement it retains every root/member and frame-hole hypothesis,
    the actual finite owner, its stack suffix and true parameter frame.
    The off-index clause remains explicit, as in upstream AdmVal. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockPositivity OpenTyping
  HoleMono SpineModel TupleTower SourceVariableBindings NestedSubstitutionReading StoredLfpDatum StoredGroupCoordinates
  NestedPosDeriv SourcePosTree SourceStackBindings SourceNodeOwners SourceNodeCoordinates SourceNodeList SourceNodeValuation SourceRootValuation.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeAdmissible.
Import BlockPositivity NestedPositivity OpenTyping.
Section Admission.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(ctx:NestCtx)(own:StoredLfpDatum.Data V)(blocks:list(StoredLfpDatum.Data V))
  (ns:list PosTree)(phi:Name->nat)(base:nat->V)(xs:list V)(root:list Expr).
Definition datum b:=SourceNodeList.datum own blocks env ns b.
Definition levels b:=SourceNodeList.levels env ns phi b.
Definition frame b:=match b with 0=>SourceRootValuation.parameters ctx base xs
  |S i=>SourceNodeList.nodeFrame C M H cval env ctx phi base xs(nth i ns SourcePosTree.defaultTree)end.
Lemma frame_positive:forall b,0<b->frame b=SourceNodeList.nodeFrame C M H cval env ctx phi base xs(SourceNodeOwners.entry ns b).
Proof. intros[|i]positive;[lia|cbn[frame];rewrite SourceNodeCoordinates.entry_successor;reflexivity]. Qed.
Definition component b n:=StoredGroupCoordinates.index(datum b)n.
Definition indexFit b m is:=HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues(datum b))(StoredLfpDatum.frozenEnv(datum b))
  (levels b)(frame b)(StoredLfpDatum.indexFields(datum b)m(levels b))is.
Definition point b m is:=TupleTowers.tupW C M(StoredLfpDatum.indexLevel(datum b)m(levels b))is.
Lemma point_member:forall b m is,indexFit b m is->P.mem C(point b m is)(StoredLfpDatum.indices C M H(datum b)(levels b)(frame b)m).
Proof. intros b m is fit;apply(TupleTowers.tupW_mem C M H);apply(TupleTowers.fitsS_fields C M H);exact fit. Qed.
Definition trueElement b m t y:=P.mem C y(P.app C M(StoredLfpDatum.carrier C M H(datum b)(levels b)(frame b)m)t).
Definition keyFrame(prog:list NestHole)(sigma:nat->V)(args:list Expr):=HoleMonotonicity.consList
  (NestedSubstitutionReading.readValues cval env phi(hiAt ctx(length prog))sigma args)base.
Local Abbreviation trueVal:=(SourceNodeValuation.trueVal C M H cval env phi ctx base xs).
Definition FittedOrBelow(G:nat->nat->V->V->Prop)(prog:list NestHole)(sigma:nat->V)coordinate b m is:=forall y,
  P.mem C y(SpineModel.apps(sigma coordinate)is)->
  (indexFit b m is->G b m(point b m is)y) /\
  (~indexFit b m is->P.mem C y(SpineModel.apps(trueVal prog coordinate)is)).
Record Val(owner:nat->nat)(G:nat->nat->V->V->Prop)(prog:list NestHole)(sigma:nat->V):Prop:={
  satisfied:Sat cval env phi(SourceVariableBindings.ContextOf(SourceStackBindings.vars ctx root prog))sigma;
  agree:HoleMonotonicity.AgreeOff(HoleMonotonicity.closedHoles(hiAt ctx(length prog))(ctxNumParams ctx)(hiAt ctx(length prog)))
    sigma(trueVal prog);
  member:forall m,m<length(ctxNames ctx)->forall is,length is=nth m(ctxNumIndices ctx)0->
    FittedOrBelow G prog sigma(hiAt ctx(length prog)-1-(ctxNumParams ctx+m))0 m is;
  nested:forall i h,nth_error(rev prog)i=Some h->
    0<owner i /\owner i<=length ns /\In h(SourceNodeOwners.group ctx(SourceNodeOwners.entry ns(owner i))) /\
    (exists middle,skipn(length prog-i)prog=middle++SourcePosTree.ancestor(SourceNodeOwners.entry ns(owner i))) /\
    keyFrame prog(trueVal prog)(keyArgs(holeKey h))=frame(owner i) /\
    forall is,length is+length(keyArgs(holeKey h))=nestArity ctx(keyName(holeKey h))->
      FittedOrBelow G prog sigma(hiAt ctx(length prog)-1-hiAt ctx i)(owner i)(component(owner i)(keyName(holeKey h)))is
}.
Definition Adm par b G rho:=match b with 0=>rho=frame 0|S i=>exists sigma,
  Val(SourceNodeOwners.owner ns par(S i))G(SourcePosTree.ancestor(nth i ns SourcePosTree.defaultTree))sigma /\
  rho=keyFrame(SourcePosTree.ancestor(nth i ns SourcePosTree.defaultTree))sigma(keyArgs(SourcePosTree.key(nth i ns SourcePosTree.defaultTree)))end.
Theorem zero:forall par G,Adm par 0 G(frame 0).
Proof. intros;reflexivity. Qed.
Theorem monotone:forall owner prog sigma(G G':nat->nat->V->V->Prop),
  (forall b m t y,G b m t y->G' b m t y)->Val owner G prog sigma->Val owner G' prog sigma.
Proof.
  intros owner prog sigma G G' grow accepted;destruct accepted as[sat agreement members frames].
  constructor;[exact sat|exact agreement| |].
  - intros m bound is size y element;destruct(members m bound is size y element)as[fit below];split;[intro fitting;apply grow;apply fit;exact fitting|exact below].
  - intros i h found;destruct(frames i h found)as[pos[bound[inside[suffix[equal values]]]]].
    split;[exact pos|split;[exact bound|split;[exact inside|split;[exact suffix|split;[exact equal|]]]]].
    intros is size y element;destruct(values is size y element)as[fit below];split;[intro fitting;apply grow;apply fit;exact fitting|exact below].
Qed.
Theorem admission_monotone:forall par b(G G':nat->nat->V->V->Prop),
  (forall b m t y,G b m t y->G' b m t y)->forall rho,Adm par b G rho->Adm par b G' rho.
Proof.
  intros par[|i]G G' grow rho accepted;[exact accepted|].
  destruct accepted as[sigma[valuation equal]];exists sigma;split;[eapply monotone;eassumption|exact equal].
Qed.
End Admission.
End SourceNodeAdmissible.
Print Assumptions SourceNodeAdmissible.admission_monotone.
