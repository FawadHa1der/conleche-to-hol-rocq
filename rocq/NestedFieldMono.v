(** Ordinary, function and active-hole cases of the full positivity
    induction. Source reductions are used only at satisfied annotated
    contexts; the stronger unframed whnf-reading oracle is unnecessary. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenSyntaxFacts OpenTyping HoleMono FlatPosMono SourceFrame SourceContext SourceClaims
  SourceVariableBindings SourceOpenBindings OpenCanonicalContext ParameterContextBridge SourceFramedReading
  NestedPosDeriv NestedPosShape SourceNestedReading NestedMonoMotive.
Import ListNotations.
Unset Implicit Arguments.
Module NestedFieldMono.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping.
Section Fields.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx).
Local Abbreviation cval:=(em_cval model).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Theorem reduced:forall prog d e w nf,
  opWhnf ops env d e=ret w->NestedMonoMotive.Field env model phi ctx prog d w nf->
  NestedMonoMotive.Field env model phi ctx prog d e nf.
Proof.
  intros prog d e w nf run next vars size bound known r depth frame typed satisfied.
  apply(next vars size bound);[|exact depth|exact frame| |exact satisfied].
  - apply(SourceVariableBindings.known_sub vars e w);[exact(proj1(proj2(normal d e w run(proj1 typed))))|exact known].
  - exact(proj1(SourceFramedReading.framed_normal env model phi _ d e w typed(normal d e w run))).
Qed.
Theorem absent:forall prog d e,
  nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))e=false->
  NestedMonoMotive.Field env model phi ctx prog d e e.
Proof.
  intros prog d e absent vars size bound known r depth frame typed satisfied.
  apply HoleMonotonicity.constOn_mono;apply(FlatPositivityMono.noOccurrence_const cval env phi ctx prog d r e frame).
  - exact(SourceFramedReading.scope d e(proj1 typed)).
  - exact absent.
Qed.
Theorem constant:forall prog d e w,
  opWhnf ops env d e=ret w->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))w=false->
  NestedMonoMotive.Field env model phi ctx prog d e
    (if nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))e then w else e).
Proof.
  intros prog d e w run no_occ;destruct(nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))e)eqn:occur.
  - apply(reduced prog d e w w run);apply absent;exact no_occ.
  - apply absent;exact occur.
Qed.
Theorem hole:forall prog d e w i ty key,
  opWhnf ops env d e=ret w->getAppFn w=EFVar i ty->nestHoleAt ctx prog i=Some key->
  length(getAppArgs w)=nestArity ctx(keyName(holeKey key))-length(keyArgs(holeKey key))->
  (forall a,In a(getAppArgs w)->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))a=false)->
  NestedMonoMotive.Field env model phi ctx prog d e w.
Proof.
  intros prog d e w i ty key run head found count no_occ;apply(reduced prog d e w w run).
  intros vars size bound known r depth frame typed satisfied.
  rewrite(FlatPositivityMono.readAt_appFn w d),head;cbn[readAt closeN].
  apply HoleMonotonicity.monoOn_holeApp.
  - rewrite length_map,count;exact(proj2 frame i key found).
  - apply Forall_forall;intros a member;apply in_map_iff in member as[b[<- member]].
    apply(FlatPositivityMono.noOccurrence_const cval env phi ctx prog d r b frame).
    + exact(proj1(Forall_forall _ _)(FlatPositivityMono.appArgs_scoped w d(SourceFramedReading.scope d w(proj1 typed)))b member).
    + exact(no_occ b member).
Qed.
Theorem pi:forall prog d kb e a b kind nb trees,
  opWhnf ops env d e=ret(EForall a b)->
  nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))a=false->
  NestedPositivity.PosD ops env ctx(NestedPositivity.field prog(S d)(S kb)(instantiate1 b(EFVar d a)0)kind nb)trees->
  NestedMonoMotive.Field env model phi ctx prog(S d)(instantiate1 b(EFVar d a)0)nb->
  NestedMonoMotive.Field env model phi ctx prog d e(EForall a(abstract1 nb d 0)).
Proof.
  intros prog d kb e a b kind nb trees run absent_a deriv body;apply(reduced prog d e(EForall a b)_ run).
  intros vars size bound known r depth frame typed satisfied;subst d.
  change(SourceVariableBindings.Known vars(EApp a b))in known;apply SourceVariableBindings.known_app in known as[known_a known_b].
  destruct(ParameterContextBridge.frame_pi_parts _ _ _(proj1 typed))as[frame_a[scope_b[bound_b leaves_b]]].
  pose proof(ParameterContextBridge.domain cval env phi _ _ a b typed)as typed_a.
  assert(constant:HoleMonotonicity.ConstOn cval env phi r(readAt(length vars)a)).
  { apply(FlatPositivityMono.noOccurrence_const cval env phi ctx prog(length vars)r a frame
      (SourceFramedReading.scope _ _ frame_a)absent_a). }
  pose proof(SourceFrame.frame_open(length vars)a b frame_a scope_b bound_b leaves_b)as opened_frame.
  pose proof(NestedPosShape.framed ops env ctx(SourceNestedReading.normal_frame env model phi ops normal)_ _ deriv opened_frame)as normalized_frame.
  assert(closed:closeN(length vars)1(abstract1 nb(length vars)0)=readAt(S(length vars))nb).
  { apply closeN_abstract1;apply SourceFrame.wscoped_range;exact(proj1 normalized_frame). }
  assert(next_typed:ParameterContextBridge.FramedType cval env phi
    (SourceVariableBindings.ContextOf(vars++[EFVar(length vars)a]))(S(length vars))(instantiate1 b(EFVar(length vars)a)0)).
  { rewrite OpenCanonicalContext.context_snoc;exact(ParameterContextBridge.open_equal cval env phi _ _ a a b typed(fun _ _=>eq_refl)). }
  assert(next_sat:NestedMonoMotive.Satisfied env model phi(vars++[EFVar(length vars)a])
    (HoleMonotonicity.under cval env phi r(readAt(length vars)a))).
  { intros s s'[x[rho[rho'[-> [-> [rel member]]]]]].
    destruct(satisfied rho rho' rel)as[old old'];rewrite OpenCanonicalContext.context_snoc;split;apply Sat_cons;split;[exact old| |exact old'|].
    - destruct(proj2(proj2 typed_a)rho old)as[_[denoted type]];exact(conj denoted(conj type member)).
    - destruct(proj2(proj2 typed_a)rho' old')as[_[denoted type]];split;[exact denoted|split;[exact type|]].
      rewrite <-(constant rho rho' rel);exact member. }
  pose proof(body(vars++[EFVar(length vars)a])ltac:(rewrite length_app;cbn[length];lia)
    (SourceOpenBindings.snoc vars a bound frame_a known_a)
    (SourceVariableBindings.known_instantiate _ _ _ _ (SourceVariableBindings.known_append vars _ b known_b)(SourceOpenBindings.append_var vars a known_a))
    (HoleMonotonicity.under cval env phi r(readAt(length vars)a))ltac:(lia)
    (FlatPositivityMono.holeFrame_under cval env phi ctx prog(length vars)r(readAt(length vars)a)depth frame)
    next_typed next_sat)as mono_body.
  change(HoleMonotonicity.MonoOn cval env phi r(EForall(readAt(length vars)a)(closeN(length vars)1(abstract1 nb(length vars)0)))).
  rewrite closed;apply HoleMonotonicity.monoOn_pi;[exact constant|exact mono_body|].
  intros rho rho' rel;destruct(satisfied rho rho' rel)as[old old'];split;intros x member.
  - exact(proj2(proj1(SourceNestedReading.reading env model phi ops normal ctx _ _ deriv(push x rho)
      (SourceFramedReading.at_open env model phi rho(length vars)a b x
        ltac:(exists(SourceVariableBindings.ContextOf vars);exact(conj typed old))member)))).
  - exact(proj2(proj1(SourceNestedReading.reading env model phi ops normal ctx _ _ deriv(push x rho')
      (SourceFramedReading.at_open env model phi rho'(length vars)a b x
        ltac:(exists(SourceVariableBindings.ContextOf vars);exact(conj typed old'))member)))).
Qed.
End Fields.
End NestedFieldMono.
Print Assumptions NestedFieldMono.pi.
