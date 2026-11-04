(** Typing of the actual instPisWith result follows from a fitting
    declared parameter spine. Substitution reads use exact closeN syntax;
    no injectivity of interpreted Pi types or typing oracle is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  OpenSyntaxFacts OpenTyping FlatPosMono HoleMono CtorReturn FlatFieldTelescope
  ParameterReading ParameterSpines ParameterResultReading DeclaredCrestReading SourceFrame.
Import ListNotations.
Unset Implicit Arguments.
Module ParameterSubstitutionTyping.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono ParameterSpines.
Module HM:=HoleMonotonicity.
Module PR:=ParameterTelescopeReading.
Section Typed.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Lemma instantiate_under_spine:forall e a d(xs:list V)rho,
  fvarRange e<=d->bvarBound e<=S(length xs)->bvarBound a=0->
  WellDenoted cval env phi rho(readAt d a)->
  (WellDenoted cval env phi(HM.consList xs rho)(closeN d(length xs)(instantiate1 e a(length xs)))<->
  WellDenoted cval env phi(HM.consList xs(push(interp cval env phi rho(readAt d a))rho))(closeN d(S(length xs))e)).
Proof.
  intros e a d xs rho hf hb ha hw;rewrite(closeN_instantiate1 e a d(length xs)hf hb ha).
  assert(harg:WellDenoted cval env phi(shiftE(length xs)0(HM.consList xs rho))(closeN d 0 a)).
  { rewrite(WellDenoted_ext cval env phi (closeN d 0 a)(PR.shiftE_consList xs rho));exact hw. }
  rewrite WellDenoted_inst by exact harg.
  assert(he:interp cval env phi(shiftE(length xs)0(HM.consList xs rho))(closeN d 0 a)=interp cval env phi rho(readAt d a)).
  { apply interp_ext;apply PR.shiftE_consList. }
  rewrite he;apply WellDenoted_ext;apply PR.instE_consList.
Qed.
Theorem substituted:forall args e off dep,
  (forall a,In a args->Scoped dep a)->fvarRange e<=dep->bvarBound e<=off+length args->
  forall prior rho,length prior=off->
  (forall a,In a args->WellDenoted cval env phi rho(readAt dep a))->
  (WellDenoted cval env phi(HM.consList prior rho)(closeN dep off(substParams e args off))<->
  WellDenoted cval env phi(HM.consList prior
    (HM.consList(map(fun a=>interp cval env phi rho(readAt dep a))args)rho))(closeN dep(off+length args)e)).
Proof.
  induction args as[|a args ih];intros e off dep ha hf hb prior rho hp hwa.
  - cbn[substParams map HM.consList length];rewrite Nat.add_0_r;reflexivity.
  - cbn[substParams];rewrite(ih(instantiate1 e a(off+length args))off dep).
    2:{ intros b hbi;apply ha;right;exact hbi. }
    2:{ apply fvarRange_instantiate1_bound;[exact hf|exact(proj1(ha a(or_introl eq_refl)))]. }
    2:{ pose proof(bvarBound_instantiate1 e a(off+length args)(proj2(ha a(or_introl eq_refl)))ltac:(cbn[length]in hb;lia));lia. }
    2:{ exact hp. }
    2:{ intros b hbi;apply hwa;right;exact hbi. }
    cbn[map HM.consList length];rewrite !FlatFieldTelescope.consList_append.
    pose proof(instantiate_under_spine e a dep(map(fun b=>interp cval env phi rho(readAt dep b))args++prior)rho hf
      ltac:(rewrite length_app,length_map;cbn[length]in hb;lia)(proj2(ha a(or_introl eq_refl)))(hwa a(or_introl eq_refl)))as he.
    rewrite length_app,length_map,hp in he;replace(length args+off)with(off+length args)in he by lia.
    replace(off+S(length args))with(S(off+length args))by lia;exact he.
Qed.
Lemma strip_type:forall n e fs body,InductiveBlocks.stripPis n e=Some(fs,body)->forall rho xs,
  WellDenoted cval env phi rho e->IsTy(interp cval env phi rho e)->HM.SpineFit cval env phi rho fs xs->
  WellDenoted cval env phi(HM.consList xs rho)body /\IsTy(interp cval env phi(HM.consList xs rho)body).
Proof.
  induction n;intros e fs body hs rho xs hw ht hf;cbn[InductiveBlocks.stripPis]in hs.
  - inversion hs;subst;destruct xs;[auto|contradiction].
  - destruct e;try discriminate;destruct(InductiveBlocks.stripPis n e2)as[[ads tail]|]eqn:hh;try discriminate;
      inversion hs;subst fs tail;destruct xs as[|x xs];[contradiction|].
    destruct hf as[hx hfit];cbn[WellDenoted]in hw;destruct hw as[hwa[hta[hwb htb]]].
    exact(IHn _ _ _ hh(push x rho)xs(hwb x hx)(htb x hx)hfit).
Qed.
Theorem specialized_type:forall args e result fs body dep,
  (forall a,In a args->Scoped dep a)->fvarRange e=0->bvarBound e=0->
  InductiveBlocks.stripPis(length args)e=Some(fs,body)->instPisWith args e=Some result->
  forall base rho,
  WellDenoted cval env phi base e->IsTy(interp cval env phi base e)->
  (forall a,In a args->WellDenoted cval env phi rho(readAt dep a))->
  HM.SpineFit cval env phi base fs(map(fun a=>interp cval env phi rho(readAt dep a))args)->
  TypeAt cval env phi rho dep result.
Proof.
  intros args e result fs body dep ha hfree hbound hs hr base rho hw ht hargs hfit.
  destruct(instPisWith_strip args e result 0 fs body ltac:(rewrite Nat.add_0_r;exact hs)hr)as[gs hg].
  cbn[InductiveBlocks.stripPis]in hg;inversion hg;subst result gs.
  destruct(PR.stripPis_bounds(length args)e fs body hs 0 0 ltac:(lia)ltac:(lia))as[hbf hbb].
  destruct(strip_type _ _ _ _ hs base _ hw ht hfit)as[hwbody htbody].
  set(values:=map(fun a=>interp cval env phi rho(readAt dep a))args).
  assert(hwd:WellDenoted cval env phi(HM.consList values rho)body).
  { eapply WellDenoted_bounded_ext with(k:=length args)(rho1:=HM.consList values base);[apply SourceFrame.bounded_spec;lia| |exact hwbody].
    intros i hi;apply ConstructorReturnReading.consList_low;unfold values;rewrite length_map;exact hi. }
  assert(hty:IsTy(interp cval env phi(HM.consList values rho)body)).
  { rewrite <-(DeclaredConstructorReading.interp_range_ext cval env phi body(length args)ltac:(lia)
      (HM.consList values base)(HM.consList values rho)ltac:(intros i hi;apply ConstructorReturnReading.consList_low;unfold values;rewrite length_map;exact hi));exact htbody. }
  unfold TypeAt,readAt;split.
  - rewrite(substituted args body 0 dep ha ltac:(lia)ltac:(lia)[]rho eq_refl hargs).
    cbn[HM.consList Nat.add];rewrite DeclaredConstructorReading.closeN_no_free by lia;exact hwd.
  - pose proof(ParameterResultReading.substituted_result cval env phi args body 0 dep ha ltac:(lia)ltac:(lia)[]rho eq_refl)as he.
    cbn[HM.consList Nat.add]in he;rewrite(DeclaredConstructorReading.closeN_no_free body ltac:(lia)dep(length args))in he;rewrite he;exact hty.
Qed.
End Typed.
End ParameterSubstitutionTyping.
Print Assumptions ParameterSubstitutionTyping.specialized_type.
