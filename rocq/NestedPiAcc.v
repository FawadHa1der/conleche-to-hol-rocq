(** Dependent-function accessibility in the full nested derivation.
    The support bound is a dependent sum of body bounds; invariance reads
    the normal output, so U4 may later discard recursive field values.
    OccChoice remains an explicit classical metatheory parameter. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenSyntaxFacts OpenTyping HoleMono HoleAcc FlatPosMono FlatPosAcc BoundInvariant SourceFrame SourceClaims
  SourceFramedReading SourceVariableBindings SourceOpenBindings OpenCanonicalContext ParameterContextBridge
  NestedPosDeriv NestedPosShape SourceNestedReading NestedMonoMotive NestedAccMotive NestedFieldAcc NestedComparableRelation.
Import ListNotations.
Unset Implicit Arguments.
Module NestedPiAcc.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono.
Section Fields.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)(w:nat).
Local Abbreviation cval:=(em_cval model).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V)).
Theorem bound_small:forall a B,(forall rho,HoleAccessibility.SmallAt C M w(B rho))->
  forall rho,HoleAccessibility.SmallAt C M w(HoleAccessibility.piBound C M H cval env phi w a B rho).
Proof.
  intros a B small rho positive;unfold HoleAccessibility.piBound.
  destruct(P.decide M(HoleAccessibility.SmallAt C M w(interp cval env phi rho a)))as[domain|large].
  - apply(P.tg_sigmaPairs_mem M H);[apply(P.tg_positive M H);exact positive|apply domain;exact positive|].
    intros x member;apply small;exact positive.
  - apply(Families.empty_mem_tg C M H).
Qed.
Theorem bound_invariant:forall prog d a nb B,
  Scoped d a->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))a=false->
  closeN d 1(abstract1 nb d 0)=readAt(S d)nb->
  NestedAccMotive.Invariant ctx prog(S d)nb B->
  NestedAccMotive.Invariant ctx prog d(EForall a(abstract1 nb d 0))
    (HoleAccessibility.piBound C M H cval env phi w(readAt d a)B).
Proof.
  intros prog d a nb B[range bounded]no_occ closed invariant ignored missing rho rho' parameters agree.
  change(HoleMonotonicity.NoBVar ignored(readAt d a)/\
    HoleMonotonicity.NoBVar(HoleMonotonicity.shiftHole ignored)(closeN d 1(abstract1 nb d 0)))in missing.
  destruct missing as[domain_missing body_missing];rewrite closed in body_missing.
  assert(domain_equal:interp cval env phi rho(readAt d a)=interp cval env phi rho'(readAt d a)).
  { apply(HoleMonotonicity.interp_noBVar cval env phi(readAt d a)
      (fun i=>HoleMonotonicity.closedHoles d(ctxNumParams ctx)(hiAt ctx(length prog))i\/ignored i)rho rho').
    - apply PositivityBoundInvariant.noBVar_or;[|exact domain_missing].
      apply(HoleMonotonicity.readAt_noBVar a(ctxNames ctx));assumption.
    - exact agree. }
  unfold HoleAccessibility.piBound.
  etransitivity;[exact(f_equal(fun A=>if P.decide M(HoleAccessibility.SmallAt C M w A)
    then P.sigmaPairs C A(fun x=>B(push x rho))else P.empty C M)domain_equal)|].
  destruct(P.decide M(HoleAccessibility.SmallAt C M w(interp cval env phi rho'(readAt d a))));[|reflexivity].
  apply(P.sigmaPairs_congr H);intros x member;apply(invariant(HoleMonotonicity.shiftHole ignored)body_missing).
  - intros[|i]inside parameter;[reflexivity|];cbn;apply parameters;lia.
  - intros[|i]absent;[reflexivity|];apply agree;intros[hole|ignored_slot];apply absent.
    + left;unfold HoleMonotonicity.closedHoles in *;lia.
    + right;exact ignored_slot.
Qed.
Theorem pi:forall prog d kb e a b kind nb trees,
  opWhnf ops env d e=ret(EForall a b)->
  nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))a=false->
  NestedPositivity.PosD ops env ctx(NestedPositivity.field prog(S d)(S kb)(instantiate1 b(EFVar d a)0)kind nb)trees->
  NestedAccMotive.Field C M H env model phi ctx w prog(S d)(instantiate1 b(EFVar d a)0)nb->
  NestedAccMotive.Field C M H env model phi ctx w prog d e(EForall a(abstract1 nb d 0)).
Proof.
  intros prog d kb e a b kind nb trees run absent_a deriv body.
  apply(NestedFieldAcc.reduced C M H env model phi ops ctx w normal prog d e(EForall a b)_ run).
  intros vars size bound known q r depth frame typed satisfied free symmetric left;subst d.
  change(SourceVariableBindings.Known vars(EApp a b))in known;apply SourceVariableBindings.known_app in known as[known_a known_b].
  destruct(ParameterContextBridge.frame_pi_parts _ _ _(proj1 typed))as[frame_a[scope_b[bound_b leaves_b]]].
  pose proof(ParameterContextBridge.domain cval env phi _ _ a b typed)as typed_a.
  assert(constant:HoleMonotonicity.ConstOn cval env phi r(readAt(length vars)a)).
  { exact(FlatPositivityAcc.accNoOccurrence_const C M H cval env phi ctx prog(length vars)q r a frame
      (SourceFramedReading.scope _ _ frame_a)absent_a). }
  pose proof(SourceFrame.frame_open(length vars)a b frame_a scope_b bound_b leaves_b)as opened_frame.
  pose proof(NestedPosShape.framed ops env ctx(SourceNestedReading.normal_frame env model phi ops normal)_ _ deriv opened_frame)as normalized_frame.
  assert(closed:closeN(length vars)1(abstract1 nb(length vars)0)=readAt(S(length vars))nb).
  { apply closeN_abstract1;apply SourceFrame.wscoped_range;exact(proj1 normalized_frame). }
  assert(next_typed:ParameterContextBridge.FramedType cval env phi
    (SourceVariableBindings.ContextOf(vars++[EFVar(length vars)a]))(S(length vars))(instantiate1 b(EFVar(length vars)a)0)).
  { rewrite OpenCanonicalContext.context_snoc;exact(ParameterContextBridge.open_equal cval env phi _ _ a a b typed(fun _ _=>eq_refl)). }
  assert(next_sat:NestedMonoMotive.Satisfied env model phi(vars++[EFVar(length vars)a])
    (HoleAccessibility.underBoth C M H cval env phi r(readAt(length vars)a))).
  { intros s s'[x[rho[rho'[-> [-> [rel[member member']]]]]]].
    destruct(satisfied rho rho' rel)as[old old'];rewrite OpenCanonicalContext.context_snoc;split;apply Sat_cons;split;[exact old| |exact old'|].
    - destruct(proj2(proj2 typed_a)rho old)as[_[denoted type]];exact(conj denoted(conj type member)).
    - destruct(proj2(proj2 typed_a)rho' old')as[_[denoted type]];exact(conj denoted(conj type member')). }
  destruct(body(vars++[EFVar(length vars)a])ltac:(rewrite length_app;cbn[length];lia)
    (SourceOpenBindings.snoc vars a bound frame_a known_a)
    (SourceVariableBindings.known_instantiate _ _ _ _ (SourceVariableBindings.known_append vars _ b known_b)(SourceOpenBindings.append_var vars a known_a))
    (HoleAccessibility.shiftQ q)(HoleAccessibility.underBoth C M H cval env phi r(readAt(length vars)a))ltac:(lia)
    (FlatPositivityAcc.accHoleFrame_under C M H cval env phi ctx prog(length vars)q r(readAt(length vars)a)depth frame)
    next_typed next_sat(fun positive=>HoleAccessibility.ptFree_underBoth C M H cval env phi q r(readAt(length vars)a)(free positive))
    (NestedComparableRelation.under_symmetric C M H cval env phi r(readAt(length vars)a)symmetric)
    (NestedComparableRelation.under_left C M H cval env phi r(readAt(length vars)a)left))
    as[point[B[access[small invariant]]]].
  assert(opened:readAt(S(length vars))(instantiate1 b(EFVar(length vars)a)0)=closeN(length vars)1 b).
  { unfold readAt;apply closeN_open_binder;[apply SourceFrame.wscoped_range;exact scope_b|exact bound_b]. }
  rewrite opened in point,access.
  assert(fibres:HoleMonotonicity.FibTyOn cval env phi r(readAt(length vars)a)(closeN(length vars)1 b)).
  { intros rho rho' rel;destruct(satisfied rho rho' rel)as[old old'].
    destruct(proj2(proj2 typed)rho old)as[grade[denoted type]].
    destruct(proj2(proj2 typed)rho' old')as[grade'[denoted' type']].
    cbn[readAt closeN WellDenoted]in denoted,denoted'.
    exact(conj(proj2(proj2(proj2 denoted)))(proj2(proj2(proj2 denoted')))). }
  split.
  - intro positive;apply(HoleAccessibility.ptOn_pi C M H cval env phi);[exact constant|exact fibres|apply point;exact positive].
  - exists(HoleAccessibility.piBound C M H cval env phi w(readAt(length vars)a)B);split.
    + apply(HoleAccessibility.accOn_pi C M H cval env phi OccChoice);assumption.
    + split;[apply bound_small;exact small|].
      apply(bound_invariant prog(length vars)a nb B).
      * exact(SourceFramedReading.scope _ _ frame_a).
      * exact absent_a.
      * exact closed.
      * exact invariant.
Qed.
End Fields.
End NestedPiAcc.
Print Assumptions NestedPiAcc.pi.
