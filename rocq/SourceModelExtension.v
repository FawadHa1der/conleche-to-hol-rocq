(** Semantic environment extension allows both fresh constants and new
    projection tables. Every previously readable term keeps its value and
    well-denotation; callers need not re-express new values in old syntax. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall EnvExtend
  EnvironmentGrowth SourceTableModel ResolvedReading.
Unset Implicit Arguments.
Module SourceModelExtension.
Import BlockInstallation.
Section Extension.
Context{V:Type}{ST:SetTheory V}.
Record Holds(env:Env)(cval:Name->(Name->nat)->V)(next:Env)(nextval:Name->(Name->nat)->V):Prop:={
  lookup:ResolvedReading.LookupExt env next;
  values:ResolvedReading.ValuesExt cval nextval env;
  projections:SourceTableModel.Projections env next
}.
Lemma refl:forall env cval,Holds env cval env cval.
Proof. intros env cval;constructor;[intros n ci hf;exact hf|intros n hr phi;reflexivity|intros n i entry hf;exact hf]. Qed.
Lemma trans:forall env cval mid midval out outval,Holds env cval mid midval->Holds mid midval out outval->Holds env cval out outval.
Proof.
  intros env cval mid midval out outval h1 h2;destruct h1 as[hl1 hv1 hp1],h2 as[hl2 hv2 hp2];constructor.
  - intros n ci hf;exact(hl2 n ci(hl1 n ci hf)).
  - intros n hr phi;rewrite(hv2 n(ResolvedReading.resolved_extend env mid hl1 n hr)phi);exact(hv1 n hr phi).
  - intros n i entry hf;exact(hp2 n i entry(hp1 n i entry hf)).
Qed.
Lemma fresh:forall env cval ci value,Env_find env(ci_name ci)=None->
  Holds env cval(mkEnv(ci::env_consts env)(env_tables env))(extend_cval cval(ci_name ci)value).
Proof.
  intros env cval ci value hf;constructor.
  - intros n old hn;exact(proj2(Env_find_prepend_other hf hn)).
  - intros n hn phi;destruct(ResolvedReading.resolved_find env n hn)as[old he];exact(extend_cval_other cval value phi hf he).
  - intros n i entry hn;exact(Env_findProj_prepend hf hn).
Qed.
Lemma grows:forall env cval next nextval,EnvironmentGrowth.Grows env cval next nextval->Holds env cval next nextval.
Proof. intros env cval next nextval h;induction h;[apply refl|eapply trans;[exact IHh|apply fresh;exact H]]. Qed.
Lemma tables:forall env cval next,env_consts next=env_consts env->SourceTableModel.Projections env next->Holds env cval next cval.
Proof.
  intros env cval next hc hp;constructor;[|intros n hr phi;reflexivity|exact hp].
  intros n ci hf;rewrite(SourceTableModel.lookup env next hc);exact hf.
Qed.
Variables(env:Env)(cval:Name->(Name->nat)->V)(next:Env)(nextval:Name->(Name->nat)->V).
Hypothesis extension:Holds env cval next nextval.
Local Definition hl:=lookup env cval next nextval extension.
Local Definition hv:=values env cval next nextval extension.
Local Definition hp:=projections env cval next nextval extension.
Lemma leaf:forall n ci,Env_find env n=Some ci->forall phi,nextval n phi=cval n phi.
Proof. intros n ci hf phi;apply hv;unfold resolved;rewrite hf;reflexivity. Qed.
Lemma literal_params:forall n ci,Env_find env n=Some ci->literalLevelParams next n=literalLevelParams env n.
Proof. intros n ci hf;unfold literalLevelParams;rewrite hf,(hl n ci hf);reflexivity. Qed.
Lemma nat_wf:natLit_wf env->natLit_wf next.
Proof. intros[c0[c1[h0[hu0[h1 hu1]]]]];exists c0,c1;repeat split;try assumption;apply hl;assumption. Qed.
Lemma string_wf:strLit_wf env->strLit_wf next.
Proof.
  intros[hn[c0[c1[c2[c3[c4[h0[u0[h1[u1[h2[u2[h3[u3[h4 u4]]]]]]]]]]]]]]];split;[apply nat_wf;exact hn|].
  exists c0,c1,c2,c3,c4;repeat split;try assumption;apply hl;assumption.
Qed.
Lemma nat_read:forall phi n,natLit_wf env->interp_natLit nextval phi n=interp_natLit cval phi n.
Proof.
  intros phi n[c0[c1[h0[u0[h1 u1]]]]];induction n;cbn[interp_natLit].
  - rewrite(leaf _ _ h0);reflexivity.
  - rewrite(leaf _ _ h1),IHn;reflexivity.
Qed.
Lemma chars_read:forall phi cs,strLit_wf env->interp_charList nextval next phi cs=interp_charList cval env phi cs.
Proof.
  intros phi cs hstr;pose proof hstr as[hn[c0[c1[c2[c3[c4[h0[u0[h1[u1[h2[u2[h3[u3[h4 u4]]]]]]]]]]]]]]].
  induction cs;cbn[interp_charList].
  - rewrite(literal_params _ _ h0),(leaf _ _ h0),(leaf _ _ h2);reflexivity.
  - rewrite(literal_params _ _ h1),(leaf _ _ h1),(leaf _ _ h2),(leaf _ _ h3),nat_read by exact hn;rewrite IHcs;reflexivity.
Qed.
Lemma string_read:forall phi cs,strLit_wf env->interp_strLit nextval next phi cs=interp_strLit cval env phi cs.
Proof.
  intros phi cs hstr;pose proof hstr as[hn[c0[c1[c2[c3[c4[h0[u0[h1[u1[h2[u2[h3[u3[h4 u4]]]]]]]]]]]]]]].
  unfold interp_strLit;rewrite(leaf _ _ h4),(chars_read phi cs hstr);reflexivity.
Qed.
Theorem denotation:forall e phi rho,WellDenoted cval env phi rho e->
  interp nextval next phi rho e=interp cval env phi rho e /\WellDenoted nextval next phi rho e.
Proof.
  induction e as[i|idx ty ih|u|c us|f ihf a iha|A ihA b ihb|A ihA B ihB|T ihT v ihv b ihb|[n|s]|T i sub ih];
    intros phi rho hw;cbn[WellDenoted interp]in hw|-*.
  - split;[reflexivity|exact I].
  - contradiction.
  - split;[reflexivity|exact I].
  - destruct hw as[ci[hfind hlen]];rewrite hfind,(hl c ci hfind),(leaf c ci hfind).
    split;[reflexivity|exists ci;auto].
  - destruct hw as[hf[ha[p[D[B[hslot[hm[hprop htype]]]]]]]].
    destruct(ihf phi rho hf)as[ef wf],(iha phi rho ha)as[ea wa];rewrite ef,ea;split;[reflexivity|split;[exact wf|split;[exact wa|exists p,D,B;auto]]].
  - destruct hw as[ha[ht[hb[B[hmem htypes]]]]];destruct(ihA phi rho ha)as[ea wa];rewrite ea;split.
    + apply lamV_congr;intros x hx;exact(proj1(ihb phi(push x rho)(hb x hx))).
    + split;[exact wa|split;[exact ht|split]].
      * intros x hx;exact(proj2(ihb phi(push x rho)(hb x hx))).
      * exists B;split;[intros x hx;rewrite(proj1(ihb phi(push x rho)(hb x hx)));apply hmem;exact hx|exact htypes].
  - destruct hw as[ha[ht[hb htypes]]];destruct(ihA phi rho ha)as[ea wa];rewrite ea;split.
    + apply piV_congr;intros x hx;exact(proj1(ihB phi(push x rho)(hb x hx))).
    + split;[exact wa|split;[exact ht|split]].
      * intros x hx;exact(proj2(ihB phi(push x rho)(hb x hx))).
      * intros x hx;rewrite(proj1(ihB phi(push x rho)(hb x hx)));apply htypes;exact hx.
  - destruct hw as[hv0 hb];destruct(ihv phi rho hv0)as[ev wv];rewrite ev.
    destruct(ihb phi(push(interp cval env phi rho v)rho)hb)as[eb wb];auto.
  - split;[apply nat_read;exact hw|apply nat_wf;exact hw].
  - split;[apply string_read;exact hw|apply string_wf;exact hw].
  - destruct hw as[[entry he]hw];destruct(ih phi rho hw)as[ee we];rewrite ee;split;[reflexivity|split;[exists entry;apply hp;exact he|exact we]].
Qed.
End Extension.
End SourceModelExtension.
Print Assumptions SourceModelExtension.denotation.
