(** Actual framed Eq.rec execution, including the source K preparation path. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge EqModel Syntax Denotes Semantics
  BasisSyntax BlockInstall BlockPositivity MajorPreparation IotaRunFacts OpenSyntaxFacts OpenTyping
  SourceFrame SourceContext SourceClaims SourceConstants SourceSpines EqIotaValues EqIotaReduction SourceEqExecution.
Import ListNotations.
Unset Implicit Arguments.
Module SourceEqReduction.
Import BlockInstallation BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Module B:=BasisSyntax.
Module E:=EqValues.
Definition rhs u v:=instantiateLevels[B.u1Name;uParamName][v;u]EqIotaValues.rhs.
Lemma closed : forall u v,hasFvar(rhs u v)=false /\ bvarBound(rhs u v)=0.
Proof. intros;split;reflexivity. Qed.
Lemma levels : forall u v,rhs u v=instL[B.u1Name;uParamName][v;u]EqIotaValues.rhs.
Proof. intros;unfold rhs;apply instantiateLevels_defined;reflexivity. Qed.
Section Reduction.
Context {V : Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variable(env:Env)(m:EnvModel env)(phi:Name->nat).
Hypothesis find_eq:Env_find env eqName=Some B.eqRaw.
Hypothesis find_refl:Env_find env eqReflName=Some B.eqReflRaw.
Hypothesis find_rec:Env_find env eqRecName=Some B.eqRecStored.
Hypothesis val_eq:forall psi,em_cval m eqName psi=@E.eqV V C M H(psi uParamName).
Hypothesis val_refl:forall psi,em_cval m eqReflName psi=pt.
Hypothesis val_rec:forall psi,em_cval m eqRecName psi=@E.eqRecV V C M H(psi uParamName)(psi B.u1Name).
Theorem reduction : forall d u v A a motive r b major,
  SourceClaims.Red env m phi d(mkAppN(EConst eqRecName[v;u])[A;a;motive;r;b;major])
    (mkAppN(rhs u v)[A;a;motive;r]).
Proof.
  intros d u v A a motive r b major hf;split.
  - apply SourceSpines.frame in hf as[_ hargs];apply SourceSpines.frame;split.
    + apply SourceConstants.closed_frame;exact(proj1(closed u v))||exact(proj2(closed u v)).
    + apply Forall_forall;intros x hx;apply(proj1(Forall_forall _ _)hargs);simpl in *;tauto.
  - split.
    + intros leaf hl;apply SourceSpines.leaves in hl;destruct hl as[hl|[x[hx hl]]].
      * rewrite(SourceConstants.closed_leaves _ (proj1(closed u v)))in hl;contradiction.
      * apply SourceSpines.leaves;right;exists x;split;[simpl in *;tauto|exact hl].
    + intros gamma rho hc hs hg hw hn;rewrite SourceSpines.reading in hw,hn|-*.
      change(readAt d(EConst eqRecName[v;u]))with(EConst eqRecName[v;u])in hw,hn|-*.
      unfold readAt at 1;rewrite closeN_of_no_fvar by exact(proj1(closed u v));rewrite levels.
      exact(@EqIotaReduction.reduction V C M H env m find_eq find_refl find_rec val_eq val_refl val_rec
        phi rho u v(readAt d A)(readAt d a)(readAt d motive)(readAt d r)(readAt d b)(readAt d major)hw hn).
Qed.
Theorem run : forall mode calls d u v A a motive r b major reduct,
  runIota mode calls env d(mkAppN(EConst eqRecName[v;u])[A;a;motive;r;b;major])=ret(Some reduct) ->
  SourceClaims.Red env m phi d(mkAppN(EConst eqRecName[v;u])[A;a;motive;r;b;major])reduct.
Proof.
  intros mode calls d u v A a motive r b major reduct hr.
  rewrite(SourceEqExecution.output env find_rec mode calls d u v A a motive r b major reduct hr).
  apply reduction.
Qed.
Theorem dispatch : forall mode calls d e reduct us,
  getAppFn e=EConst eqRecName us ->runIota mode calls env d e=ret(Some reduct) ->
  SourceClaims.Red env m phi d e reduct.
Proof.
  intros mode calls d e reduct us hh hr.
  destruct(IotaRunFacts.iota_success mode(fullOps calls)(prepareMajor mode calls)env d e reduct hr)
    as[c[levels[cv[mi[rp[rules[prepared[hhead[hc[ha[hu rest]]]]]]]]]]].
  rewrite hh in hhead;inversion hhead;subst c levels.
  rewrite find_rec in hc;inversion hc;subst cv mi rp rules.
  change(length us=2)in hu;destruct us as[|v us];[discriminate|].
  destruct us as[|u us];[discriminate|];destruct us;[|discriminate].
  change(length(getAppArgs e)=6)in ha.
  destruct(getAppArgs e)as[|A args]eqn:hargs;[discriminate|].
  destruct args as[|a args];[discriminate|];destruct args as[|motive args];[discriminate|].
  destruct args as[|r args];[discriminate|];destruct args as[|b args];[discriminate|].
  destruct args as[|major args];[discriminate|];destruct args;[|discriminate].
  pose proof(mkAppN_getApp e)as he;rewrite hh,hargs in he;rewrite <-he in hr|-*.
  eapply run;exact hr.
Qed.
End Reduction.
End SourceEqReduction.
Print Assumptions SourceEqReduction.run.
Print Assumptions SourceEqReduction.dispatch.
