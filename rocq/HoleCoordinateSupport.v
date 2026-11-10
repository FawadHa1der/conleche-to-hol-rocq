(** The common finite support preserves the entire fitted field spine and
    every result-index reading, before assuming that an index tuple belongs
    to its tower. This stronger form feeds the source LfpDatum coordinate
    fit, whose accessibility quantifies over arbitrary index values. It
    uses the same derived bound and source field invariants as HoleFitAcc;
    no new accessibility primitive is introduced. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Access
  Syntax Denotes Semantics HoleMono HoleAcc TeleAcc HoleFrame HoleFitAcc.
Import ListNotations.
Unset Implicit Arguments.
Module HoleCoordinateSupport.
Module HM:=HoleMonotonicity.
Module HF:=MemberHoleFrames.
Module TA:=TelescopeAccessibility.
Module HFA:=HoleFitAccessibility.
Section Support.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Local Notation "x ∈ y":=(P.mem C x y)(at level 50).
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(w k:nat)(u:nat->nat)
  (ids:nat->list Expr)(params:nat->V)(fields results:nat->list(list Expr))
  (ord:nat->nat->nat->bool)(af:nat->nat->nat->(nat->V)->V).
Local Abbreviation indices:=(HF.indices C M H cval env phi u ids params).
Local Abbreviation frame:=(HF.frame C M H cval env phi k u ids params).
Local Abbreviation rel:=(HF.accRel C M H cval env phi w k u ids params).
Local Abbreviation q:=(HF.MemberQ k ids).
Local Abbreviation emptyTuple:=(Accessibility.emptyTup C M indices).
Local Abbreviation bound:=(HFA.blockBound C M H cval env phi w k u ids params fields ord af).
Hypothesis bound_agree:forall m,m<k->forall j,j<length(fields m)->forall l rho rho',
  TA.TAgr k(ord m j)l rho rho'->af m j l rho=af m j l rho'.
Hypothesis ordinary_agree:forall m,m<k->forall j,j<length(fields m)->
  TA.OrdinaryReadings C M H cval env phi k(ord m j)0(nth j(fields m)[]).
Hypothesis accessible:forall m,m<k->forall j,j<length(fields m)->
  TA.TeleAccP C M H cval env phi w(af m j)0 q rel(nth j(fields m)[]).
Hypothesis results_agree:forall m,m<k->forall j,j<length(fields m)->forall X Y,
  Tuples.InTupleSpace C M w k indices X->Tuples.InTupleSpace C M w k indices Y->forall xs,
  HM.SpineFit cval env phi(frame X)(nth j(fields m)[])xs->
  HM.SpineFit cval env phi(frame Y)(nth j(fields m)[])xs->forall e,In e(nth j(results m)[])->
  interp cval env phi(HM.consList xs(frame X))e=interp cval env phi(HM.consList xs(frame Y))e.
Theorem support:forall X,Tuples.InTupleSpace C M w k indices X->forall m j fs xs,
  m<k->nth_error(fields m)j=Some fs->HM.SpineFit cval env phi(frame X)fs xs->
  exists B(g:V->nat*(V*V)),Families.Subset C B bound /\
    (forall b,b ∈ B->Accessibility.InTup C M k indices X(g b)) /\
    forall Y,Tuples.InTupleSpace C M w k indices Y->
      (forall b,b ∈ B->Accessibility.InTup C M k indices Y(g b))->
      HM.SpineFit cval env phi(frame Y)fs xs /\
      forall e,In e(nth j(results m)[])->
        interp cval env phi(HM.consList xs(frame X))e=interp cval env phi(HM.consList xs(frame Y))e.
Proof.
  intros X hX m j fs xs hm hfs hsp.
  assert(hj:j<length(fields m))by(apply nth_error_Some;rewrite hfs;discriminate).
  assert(hefs:nth j(fields m)[]=fs)by(apply nth_error_nth;exact hfs).
  pose proof(ordinary_agree m hm j hj)as hord;rewrite hefs in hord.
  pose proof(accessible m hm j hj)as htele;rewrite hefs in htele.
  destruct(TA.teleBound_support C M H cval env phi w k(ord m j)(af m j)(bound_agree m hm j hj)
    fs 0 q rel hord htele(frame X)(HF.accRel_refl C M H cval env phi w k u ids params X hX)xs hsp)
    as[B[g[hB[hg hkeep]]]].
  assert(hempty:Tuples.InTupleSpace C M w k indices emptyTuple)by apply(Accessibility.emptyTup_mem C M H).
  assert(hrel:rel(frame X)(frame emptyTuple))by(exists X,emptyTuple;repeat split;auto).
  assert(hbound:TA.teleBound C M H cval env phi w(ord m j)(af m j)0 fs(frame X)=
    HFA.ctorBound C M H cval env phi w k u ids params fields ord af m j).
  { unfold HFA.ctorBound;rewrite hefs;apply(TA.teleBound_agr C M H cval env phi w k(ord m j)(af m j));
      [exact(bound_agree m hm j hj)|exact hord|exact(HF.accRel_tagr C M H cval env phi w k u ids params _ _ hrel(ord m j))]. }
  set(pred:=fun b=>HF.FitsOcc C M H cval env phi k ids params(g b)).
  exists(P.sep C M B pred),(fun b=>HF.occOf C M k u(g b));split.
  - intros a ha;apply(P.mem_sep M H)in ha as[ha _];pose proof(hB a ha)as hh;rewrite hbound in hh.
    apply(HFA.subset_finUnion C M H _ k m hm);apply(HFA.subset_finUnion C M H _ (length(fields m))j hj);exact hh.
  - split.
    + intros a ha;apply(P.mem_sep M H)in ha as[ha hp];apply(HF.inTup_occOf C M H cval env phi k u ids params X(g a));
        [exact(proj1(hg a ha))|exact hp|exact(proj2(hg a ha))].
    + intros Y hY hheld.
      assert(hsp':HM.SpineFit cval env phi(frame Y)fs xs).
      { apply(hkeep(frame Y));[exists X,Y;repeat split;auto|].
        intros a ha;destruct(P.decide M(pred a))as[hp|hp].
        - apply(HF.holds_of_inTup C M H cval env phi k u ids params Y(g a));
            [exact(proj1(hg a ha))|exact hp|apply hheld;apply(P.mem_sep M H);auto].
        - apply(HF.holds_of_nofit C M H cval env phi w k u ids params X Y hX hY(g a));
            [exact(proj1(hg a ha))|exact hp|exact(proj2(hg a ha))]. }
      split;[exact hsp'|intros e he;apply(results_agree m hm j hj X Y hX hY xs);rewrite ?hefs;assumption].
Qed.
End Support.
End HoleCoordinateSupport.
Print Assumptions HoleCoordinateSupport.support.
