(** Full nested telescope accessibility, with raw source annotations and
    normalized semantic fields. Each bound is constructed by the field
    induction and is invariant on the retained output's unused slots. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenTyping HoleMono HoleAcc FlatPosMono FlatPosAcc FlatTeleAcc SourceFrame SourceClaims SourceVariableBindings
  SourceOpenBindings OpenCanonicalContext ParameterContextBridge SourceFramedReading
  NestedPosDeriv SourceNestedReading NestedMonoMotive NestedAccMotive NestedComparableRelation.
Import ListNotations.
Unset Implicit Arguments.
Module NestedTelescopeAcc.
Import BlockInstallation BlockPositivity OpenTyping.
Section Telescope.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)(w:nat).
Local Abbreviation cval:=(em_cval model).
Fixpoint Steps prog d fields q r:Prop:=match fields with
  |[]=>True
  |nf::rest=>exists B,HoleAccessibility.AccOn C M H cval env phi w q r B(readAt d nf)/\
    (forall rho,HoleAccessibility.SmallAt C M w(B rho))/\NestedAccMotive.Invariant ctx prog d nf B/\
    Steps prog(S d)rest(HoleAccessibility.shiftQ q)(HoleAccessibility.underBoth C M H cval env phi r(readAt d nf)) end.
Definition Telescope prog d cur fields:=forall vars,length vars=d->SourceOpenBindings.Bound vars->
  SourceVariableBindings.Known vars cur->forall q r,hiAt ctx(length prog)<=d->
  FlatPositivityAcc.AccHoleFrame ctx prog d q r->
  ParameterContextBridge.FramedType cval env phi(SourceVariableBindings.ContextOf vars)d cur->
  NestedMonoMotive.Satisfied env model phi vars r->
  (w<>0->HoleAccessibility.PtFreeOn C M H q r)->
  NestedComparableRelation.Symmetric r->NestedComparableRelation.LeftReflexive r->Steps prog d fields q r.
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Theorem nil:forall prog d cur,Telescope prog d cur[].
Proof. intros prog d cur vars size bound known q r depth frame typed satisfied free symmetric left;exact I. Qed.
Theorem cons:forall prog d a b kind nd fields trees,
  NestedPositivity.PosD ops env ctx(NestedPositivity.field prog d 0 a kind nd)trees->
  NestedAccMotive.Field C M H env model phi ctx w prog d a nd->
  Telescope prog(S d)(instantiate1 b(EFVar d a)0)fields->
  Telescope prog d(EForall a b)(nd::fields).
Proof.
  intros prog d a b kind nd fields trees deriv field tail vars size bound known q r depth frame typed satisfied free symmetric left.
  subst d;change(SourceVariableBindings.Known vars(EApp a b))in known.
  apply SourceVariableBindings.known_app in known as[known_a known_b].
  pose proof(ParameterContextBridge.domain cval env phi _ _ a b typed)as typed_a.
  assert(equal:forall rho,Sat cval env phi(SourceVariableBindings.ContextOf vars)rho->
    interp cval env phi rho(readAt(length vars)a)=interp cval env phi rho(readAt(length vars)nd)).
  { intros rho0 sat;exact(proj2(SourceNestedReading.reading env model phi ops normal ctx _ _ deriv rho0
      ltac:(exists(SourceVariableBindings.ContextOf vars);exact(conj typed_a sat)))). }
  destruct(field vars eq_refl bound known_a q r depth frame typed_a satisfied free symmetric left)as[point[B[access[small invariant]]]].
  exists B;split.
  - apply(HoleAccessibility.accOn_eqOn C M H cval env phi w q r
      (Sat cval env phi(SourceVariableBindings.ContextOf vars))B(readAt(length vars)nd)(readAt(length vars)a));
      [exact satisfied|intros rho sat;symmetry;exact(equal rho sat)|exact access].
  - split;[exact small|split;[exact invariant|]].
    apply(tail(vars++[EFVar(length vars)a])).
    + rewrite length_app;cbn[length];lia.
    + apply SourceOpenBindings.snoc;[exact bound|exact(proj1 typed_a)|exact known_a].
    + apply SourceVariableBindings.known_instantiate.
      * apply SourceVariableBindings.known_append;exact known_b.
      * apply SourceOpenBindings.append_var;exact known_a.
    + lia.
    + apply FlatPositivityAcc.accHoleFrame_under;assumption.
    + rewrite OpenCanonicalContext.context_snoc.
      exact(ParameterContextBridge.open_equal cval env phi _ _ a a b typed(fun _ _=>eq_refl)).
    + intros s s'[x[rho[rho'[-> [-> [related[member member']]]]]]].
      destruct(satisfied rho rho' related)as[old old'].
      rewrite OpenCanonicalContext.context_snoc;split;apply Sat_cons;split;[exact old| |exact old'|].
      * destruct(proj2(proj2 typed_a)rho old)as[_[denoted type]];split;[exact denoted|split;[exact type|]].
        rewrite equal by exact old;exact member.
      * destruct(proj2(proj2 typed_a)rho' old')as[_[denoted type]];split;[exact denoted|split;[exact type|]].
        rewrite equal by exact old';exact member'.
    + intro positive;apply HoleAccessibility.ptFree_underBoth;apply free;exact positive.
    + apply NestedComparableRelation.under_symmetric;exact symmetric.
    + apply NestedComparableRelation.under_left;exact left.
Qed.
End Telescope.
End NestedTelescopeAcc.
Print Assumptions NestedTelescopeAcc.cons.
