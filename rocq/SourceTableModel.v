(** Checked projection-table insertion preserves the semantic model.
    Interpretations depend on constant lookups; WellDenoted additionally
    needs old projection entries to survive. Both facts are proved from
    the actual table guards. This does not assert the semantic typing or
    reduction laws for newly installed projection operations. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall BlockTail.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTableModel.
Import BlockInstallation UniformBlockInstall.
Definition Projections env env':=forall n i entry,
  Env_findProj env n i=Some entry->Env_findProj env' n i=Some entry.
Lemma lookup:forall env env',env_consts env'=env_consts env->forall n,Env_find env' n=Env_find env n.
Proof. intros env env' he n;unfold Env_find;rewrite he;reflexivity. Qed.
Lemma checked_projections:forall t c lps np nf sort guards cv env out,
  checkStructProjTable t c lps np nf sort guards cv env=ret out->Projections env out.
Proof.
  intros t c lps np nf sort guards cv env out hr;unfold checkStructProjTable in hr.
  apply bind_ok in hr as[bodies[hb hr]];apply bind_ok in hr as[[][hs hr]];
    apply bind_ok in hr as[[][ht hr]];apply bind_ok in hr as[[][hf hr]];inversion hr;subst out.
  apply guard_ok in hf as[hfresh _];apply negb_true_iff in hfresh.
  apply guard_ok in ht as[ht _].
  intros n i entry hp;unfold Env_findProj,Env_findTable,Env_find in hp|-*;
    cbn[env_consts env_tables find_table pt_structName].
  destruct(Name_eqb t n)eqn:hn.
  - apply Name_eqb_eq in hn;subst n.
    unfold Env_findTable in hfresh;unfold Env_find in *.
    destruct(find_const(env_consts env)t);[|discriminate].
    destruct(find_table(env_tables env)t);discriminate.
  - exact hp.
Qed.
Theorem batch_projections:forall p entries env out,
  checkBlockTables p entries env=ret out->Projections env out.
Proof.
  intros p entries;induction entries as[|[ms[ctors sorts]]rest ih];intros env out hr.
  - inversion hr;intros n i entry hp;exact hp.
  - cbn[checkBlockTables]in hr;apply bind_ok in hr as[next[hn hr]].
    assert(hstep:Projections env next).
    { destruct ctors as[|[cv nf][|ca cs]];try(inversion hn;intros n i entry hp;exact hp).
      destruct sorts as[|sorts[|ss restSorts]];try(inversion hn;intros n i entry hp;exact hp).
      destruct(InductiveBlocks.ms_nIdx ms =? 0);[eapply checked_projections;exact hn|inversion hn;intros n i entry hp;exact hp]. }
    intros n i entry hp;exact(ih next out hr n i entry(hstep n i entry hp)).
Qed.
Section Semantics.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env env':Env).
Hypothesis constants:env_consts env'=env_consts env.
Lemma char_list:forall phi cs,interp_charList cval env' phi cs=interp_charList cval env phi cs.
Proof.
  intros phi cs;induction cs;cbn[interp_charList];unfold literalLevelParams;
    rewrite(lookup env env' constants);[reflexivity|rewrite IHcs;reflexivity].
Qed.
Theorem reading:forall e phi rho,interp cval env' phi rho e=interp cval env phi rho e.
Proof.
  induction e;intros phi rho;cbn[interp];try reflexivity.
  - rewrite(lookup env env' constants);reflexivity.
  - rewrite IHe1,IHe2;reflexivity.
  - rewrite IHe1;apply lamV_congr;intros x hx;apply IHe2.
  - rewrite IHe1;apply piV_congr;intros x hx;apply IHe2.
  - rewrite IHe2;apply IHe3.
  - destruct l;[reflexivity|unfold interp_strLit;rewrite char_list;reflexivity].
  - rewrite IHe;reflexivity.
Qed.
Hypothesis projections:Projections env env'.
Theorem well_denoted:forall e phi rho,WellDenoted cval env phi rho e->WellDenoted cval env' phi rho e.
Proof.
  induction e;intros phi rho hw;cbn[WellDenoted]in hw|-*;try exact hw.
  - rewrite(lookup env env' constants);exact hw.
  - destruct hw as[hf[ha[mode[A[B[hfmem[hamem[hprop htype]]]]]]]];split;[apply IHe1;exact hf|split;[apply IHe2;exact ha|]].
    exists mode,A,B;rewrite(reading e1 phi rho),(reading e2 phi rho);auto.
  - destruct hw as[hd[ht[hb[B[hm hB]]]]];rewrite(reading e1 phi rho);split;[apply IHe1;exact hd|split;[exact ht|split]].
    + intros x hx;apply IHe2;apply hb;exact hx.
    + exists B;split;[intros x hx;rewrite(reading e2 phi(push x rho));apply hm;exact hx|exact hB].
  - destruct hw as[hd[ht[hb hB]]];rewrite(reading e1 phi rho);split;[apply IHe1;exact hd|split;[exact ht|split]].
    + intros x hx;apply IHe2;apply hb;exact hx.
    + intros x hx;rewrite(reading e2 phi(push x rho));apply hB;exact hx.
  - destruct hw as[hv hb];split;[apply IHe2;exact hv|rewrite(reading e2 phi rho);apply IHe3;exact hb].
  - destruct l;unfold strLit_wf,natLit_wf;repeat rewrite(lookup env env' constants);exact hw.
  - destruct hw as[[entry hp]he];split;[exists entry;apply projections;exact hp|apply IHe;exact he].
Qed.
End Semantics.
Section Models.
Context{V:Type}{ST:SetTheory V}.
Definition model:forall env env',env_consts env'=env_consts env->Projections env env'->EnvModel env->EnvModel env'.
Proof.
  intros env env' hc hp m;refine(mkEnvModel env'(em_cval m)(em_cval_congr m) _ _ _ _ _ _).
  - intros c ci hf phi rho ls hl;rewrite(lookup env env' hc)in hf.
    destruct(@em_type_ok V ST env m c ci hf phi rho ls hl)as[hw[ht hm]].
    split;[exact(well_denoted _ _ _ hc hp _ _ _ hw)|].
    rewrite(reading _ _ _ hc _ _ _),(reading _ _ _ hc _ _ _);auto.
  - intros ci hi phi rho;rewrite hc in hi;destruct(@em_mem V ST env m ci hi phi rho)as[hw hm].
    split;[exact(well_denoted _ _ _ hc hp _ _ _ hw)|rewrite(reading _ _ _ hc _ _ _);exact hm].
  - intros c ci v hf hv phi rho ls hl;rewrite(lookup env env' hc)in hf.
    destruct(@em_unfold V ST env m c ci v hf hv phi rho ls hl)as[hw hm].
    split;[exact(well_denoted _ _ _ hc hp _ _ _ hw)|rewrite(reading _ _ _ hc _ _ _);exact hm].
  - intros ci psi hf;rewrite(lookup env env' hc)in hf;exact(@em_false_empty V ST env m ci psi hf).
  - intros ci psi hf;rewrite(lookup env env' hc)in hf;exact(@em_empty_empty V ST env m ci psi hf).
  - intros ci u phi A a b hf hA ha hb;rewrite(lookup env env' hc)in hf;exact(@em_eq_law V ST env m ci u phi A a b hf hA ha hb).
Defined.
Definition checked:forall p entries env out,
  checkBlockTables p entries env=ret out->EnvModel env->EnvModel out.
Proof. intros p entries env out hr;exact(model env out(checkBlockTables_constants _ _ _ _ hr)(batch_projections _ _ _ _ hr)). Defined.
Theorem checked_values:forall p entries env out hr(m:EnvModel env),
  em_cval(checked p entries env out hr m)=em_cval m.
Proof. reflexivity. Qed.
End Models.
End SourceTableModel.
Print Assumptions SourceTableModel.checked.
