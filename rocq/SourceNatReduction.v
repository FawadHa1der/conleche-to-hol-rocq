(** Framed source reductions for the actual stored Nat recursor rules. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Omega NatModel Syntax Denotes Semantics
  BasisSyntax BlockInstall BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping
  SourceFrame SourceContext SourceClaims SourceConstants SourceReduction SourceSpines NatIota NatIotaExecution.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNatReduction.
Import BlockInstallation BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Module B:=BasisSyntax.
Module N:=NatValues.
Definition zeroRhs l:=instantiateLevels[uParamName][l]NatIota.zeroRhs.
Definition succRhs l:=instantiateLevels[uParamName][l]NatIota.succRhs.
Lemma zero_closed : forall l,hasFvar(zeroRhs l)=false /\ bvarBound(zeroRhs l)=0.
Proof. intros;split;reflexivity. Qed.
Lemma succ_closed : forall l,hasFvar(succRhs l)=false /\ bvarBound(succRhs l)=0.
Proof. intros;split;reflexivity. Qed.
Section Reduction.
Context {V : Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variable(env:Env)(m:EnvModel env)(phi:Name->nat).
Hypothesis find_nat:Env_find env natName=Some B.natRaw.
Hypothesis find_zero:Env_find env natZeroName=Some B.natZeroRaw.
Hypothesis find_succ:Env_find env natSuccName=Some B.natSuccRaw.
Hypothesis find_rec:Env_find env natRecName=Some B.natRecRaw.
Hypothesis val_nat:forall psi,em_cval m natName psi=Ordinals.omega C M.
Hypothesis val_zero:forall psi,em_cval m natZeroName psi=P.empty C M.
Hypothesis val_succ:forall psi,em_cval m natSuccName psi=@N.natSuccV V C M H.
Hypothesis val_rec:forall psi,em_cval m natRecName psi=@N.natRecV V C M H(psi uParamName).
Theorem zero : forall d l us motive z s,
  SourceClaims.Red env m phi d(mkAppN(EConst natRecName[l])[motive;z;s;EConst natZeroName us])
    (mkAppN(zeroRhs l)[motive;z;s]).
Proof.
  intros d l us motive z s hf;split.
  - apply SourceSpines.frame in hf as[_ hargs];apply SourceSpines.frame;split.
    + apply SourceConstants.closed_frame;exact(proj1(zero_closed l))||exact(proj2(zero_closed l)).
    + apply Forall_forall;intros x hx;apply(proj1(Forall_forall _ _)hargs);simpl in *;tauto.
  - split.
    + intros leaf hl;apply SourceSpines.leaves in hl;destruct hl as[hl|[x[hx hl]]].
      * rewrite(SourceConstants.closed_leaves _ (proj1(zero_closed l)))in hl;contradiction.
      * apply SourceSpines.leaves;right;exists x;split;[simpl in *;tauto|exact hl].
    + intros gamma rho hc hs hg hw hn.
      assert(hu:us=[]).
      { destruct(proj1(proj2 hw))as[ci[hfind hlen]].
        rewrite find_zero in hfind;inversion hfind;subst ci.
        apply length_zero_iff_nil;exact hlen. }
      subst us;rewrite SourceSpines.reading in hw,hn|-*.
      change(readAt d(EConst natRecName[l]))with(EConst natRecName[l])in hw,hn|-*.
      unfold readAt at 1;rewrite closeN_of_no_fvar by exact(proj1(zero_closed l)).
      unfold zeroRhs;rewrite NatIotaExecution.zero_levels.
      exact(@NatIota.zero_red_sound V C M H env m find_nat find_zero find_succ find_rec
        val_nat val_zero val_succ val_rec phi gamma l(readAt d motive)(readAt d z)(readAt d s)rho hs hw hn).
Qed.
Theorem successor : forall d l us motive z s n,
  SourceClaims.Red env m phi d(mkAppN(EConst natRecName[l])[motive;z;s;EApp(EConst natSuccName us)n])
    (mkAppN(succRhs l)[motive;z;s;n]).
Proof.
  intros d l us motive z s n hf;split.
  - apply SourceSpines.frame in hf as[_ hargs];apply SourceSpines.frame;split.
    + apply SourceConstants.closed_frame;exact(proj1(succ_closed l))||exact(proj2(succ_closed l)).
    + apply Forall_forall;intros x hx;change(In x([motive;z;s]++[n]))in hx;apply in_app_iff in hx.
      destruct hx as[hx|[<-|[]]].
      * apply(proj1(Forall_forall _ _)hargs);simpl in *;tauto.
      * assert(hfn:Frame d(EApp(EConst natSuccName us)n)).
        { apply(proj1(Forall_forall _ _)hargs);simpl;tauto. }
        exact(proj2(proj1(SourceReduction.frame_app d(EConst natSuccName us)n)hfn)).
  - split.
    + intros leaf hl;apply SourceSpines.leaves in hl;destruct hl as[hl|[x[hx hl]]].
      * rewrite(SourceConstants.closed_leaves _ (proj1(succ_closed l)))in hl;contradiction.
      * change(In x([motive;z;s]++[n]))in hx;apply in_app_iff in hx.
        destruct hx as[hx|[<-|[]]];apply SourceSpines.leaves;right.
        -- exists x;split;[simpl in *;tauto|exact hl].
        -- exists(EApp(EConst natSuccName us)n);split;[simpl;tauto|exact hl].
    + intros gamma rho hc hs hg hw hn.
      assert(hu:us=[]).
      { destruct(proj1(proj1(proj2 hw)))as[ci[hfind hlen]].
        rewrite find_succ in hfind;inversion hfind;subst ci.
        apply length_zero_iff_nil;exact hlen. }
      subst us;rewrite SourceSpines.reading in hw,hn|-*.
      change(readAt d(EConst natRecName[l]))with(EConst natRecName[l])in hw,hn|-*.
      unfold readAt at 1;rewrite closeN_of_no_fvar by exact(proj1(succ_closed l)).
      unfold succRhs;rewrite NatIotaExecution.succ_levels.
      exact(@NatIota.succ_red_sound V C M H env m find_nat find_zero find_succ find_rec
        val_nat val_zero val_succ val_rec phi gamma l(readAt d motive)(readAt d z)(readAt d s)(readAt d n)rho hs hw hn).
Qed.
End Reduction.
End SourceNatReduction.
Print Assumptions SourceNatReduction.zero.
Print Assumptions SourceNatReduction.successor.
