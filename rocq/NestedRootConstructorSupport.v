(** Actual arbitrary nested root telescope -> one finite support bound
    for its fitted constructor payloads. The full positivity induction is
    consumed on the real parameter/member annotation context. Bounds are
    constant across candidate tuples because all parameters are fixed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenTyping HoleMono HoleAcc HoleFrame FlatPosAcc FlatTeleAcc FieldWalkFacts
  SourceFrame SourceClaims SourceVariableBindings SourceOpenBindings ParameterContextBridge
  NestedPosDeriv NestedMonoMotive NestedTelescopeAcc NestedFiniteSupport NestedMemberFrame.
Import ListNotations.
Unset Implicit Arguments.
Module NestedRootConstructorSupport.
Import BlockInstallation BlockPositivity OpenTyping.
Section Support.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(params:nat->V).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation indices:=(MemberHoleFrames.indices C M H cval env phi u ids params).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi k u ids params).
Local Abbreviation rel:=(MemberHoleFrames.accRel C M H cval env phi w k u ids params).
Local Abbreviation q:=(MemberHoleFrames.MemberQ k ids).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Hypothesis arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Variables(vars:list Expr).
Hypothesis depth:length vars=hiAt ctx 0.
Hypothesis bindings:SourceOpenBindings.Bound vars.
Hypothesis satisfied:NestedMonoMotive.Satisfied env model phi vars rel.
Theorem constructor:forall n cur kinds fields res trees,
  NestedPositivity.PosD ops env ctx(NestedPositivity.tele[](hiAt ctx 0)n 0 cur kinds fields res)trees->
  ConstructorFieldWalk.U4 kinds n(closeTelescope fields(hiAt ctx 0)res)->
  SourceVariableBindings.Known vars cur->
  ParameterContextBridge.FramedType cval env phi(SourceVariableBindings.ContextOf vars)(hiAt ctx 0)cur->
  NestedTelescopeAcc.Telescope C M H env model phi ctx w[](hiAt ctx 0)cur fields->
  FlatTelescopeAccessibility.FieldsBoundOn C M H cval env phi w rel(FlatTelescopeAccessibility.readFields(hiAt ctx 0)fields)->
  exists A,HoleAccessibility.SmallAt C M w A/\forall X,Tuples.InTupleSpace C M w k indices X->forall xs,
    HoleMonotonicity.SpineFit cval env phi(frame X)(FlatTelescopeAccessibility.readFields(hiAt ctx 0)fields)xs->
    exists B(g:V->HoleAccessibility.Occ),Families.Subset C B A/\
      (forall b,P.mem C b B->HoleAccessibility.Adm q(g b)/\HoleAccessibility.Holds C M H(frame X)(g b))/\
      forall Y,Tuples.InTupleSpace C M w k indices Y->
        (forall b,P.mem C b B->HoleAccessibility.Holds C M H(frame Y)(g b))->
        HoleMonotonicity.SpineFit cval env phi(frame Y)(FlatTelescopeAccessibility.readFields(hiAt ctx 0)fields)xs.
Proof.
  intros n cur kinds fields res trees deriv unused known typed induction domains.
  pose proof(induction vars depth bindings known q rel(Nat.le_refl _)
    (NestedMemberFrame.hole_frame C M H cval env phi ctx w u ids params arity)typed satisfied
    (MemberHoleFrames.accRel_ptFree C M H cval env phi w k u ids params)
    (NestedMemberFrame.symmetric C M H cval env phi ctx w u ids params)
    (NestedMemberFrame.left C M H cval env phi ctx w u ids params))as steps.
  destruct(NestedFiniteSupport.support C M H env model phi ops ctx normal[]n cur kinds fields res trees
    deriv(proj1 typed)unused w q rel steps domains)as[bound[small[uniform support]]].
  exists(bound(frame(fun _=>P.empty C M)));split;[apply small|].
  intros X candidate xs fit.
  destruct(support(frame X)(MemberHoleFrames.accRel_refl C M H cval env phi w k u ids params X candidate)xs fit)
    as[B[g[bounded[items keep]]]].
  exists B,g;split.
  - intros b member;pose proof(bounded b member)as inside.
    assert(equal:bound(frame X)=bound(frame(fun _=>P.empty C M))).
    { apply uniform;apply(NestedMemberFrame.parameter_agreement C M H cval env phi ctx u ids params). }
    rewrite <-equal;exact inside.
  - split;[exact items|].
    intros Y candidate' held;apply(keep(frame Y));[exists X,Y;auto|exact held].
Qed.
End Support.
End NestedRootConstructorSupport.
Print Assumptions NestedRootConstructorSupport.constructor.
