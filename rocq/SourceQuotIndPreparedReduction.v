(** Actual Quot.ind reduction after arbitrary source major preparation. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Quotient Syntax Denotes Semantics
  BasisSyntax BlockInstall IotaExecution IotaRunFacts MajorPreparation CoreReduction CoreKnot
  OpenTyping SourceFrame SourceContext SourceClaims SourceConstants SourceReduction SourceSpines
  QuotIota QuotIotaSound QuotIotaExecution SourceQuotIndReduction SourceMajorVerified.
Import ListNotations.
Unset Implicit Arguments.
Module SourceQuotIndPreparedReduction.
Import BlockInstallation MajorPreparation OpenTyping SourceFrame SourceContext.
Module B:=BasisSyntax.
Module E:=QuotIotaExecution.
Section Execution.
Variable env:Env.
Hypothesis find_ind:Env_find env quotIndName=Some B.quotIndStored.
Lemma decompose : forall mode calls d u A R motive f major,
  runIota mode calls env d(mkAppN(EConst quotIndName[u])[A;R;motive;f;major])=
  (prepared <- prepareMajor mode calls env d quotIndName[E.indRule]major ;;
    IotaExecution.iotaPrepared mode(fullOps calls)env d(toConstantVal B.quotIndStored)4 4
      [E.indRule][u][A;R;motive;f;major]prepared).
Proof.
  intros;cbn[runIota IotaExecution.iotaRec mkAppN getAppFn getAppArgs];rewrite find_ind;reflexivity.
Qed.
End Execution.
Section Reduction.
Context {V : Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variable(env:Env)(m:EnvModel env)(phi:Name->nat).
Hypothesis find_mk:Env_find env quotMkName=Some B.quotMkRaw.
Hypothesis find_ind:Env_find env quotIndName=Some B.quotIndStored.
Hypothesis val_ind:forall psi,em_cval m quotIndName psi=@Quotients.quotIndV V C M.
Variable(calls:MajorPreparation.Calls)(mode:CheckMode)(d:nat).
Hypothesis preparation:forall a b,prepareMajor mode calls env d quotIndName[E.indRule]a=ret b ->
  SourceClaims.Red env m phi d a b.
Theorem induction : forall u A R motive f major reduct,
  runIota mode calls env d(mkAppN(EConst quotIndName[u])[A;R;motive;f;major])=ret(Some reduct) ->
  SourceClaims.Red env m phi d(mkAppN(EConst quotIndName[u])[A;R;motive;f;major])reduct.
Proof.
  intros u A R motive f major reduct hr hf;rewrite decompose in hr by exact find_ind.
  apply bind_ok in hr as[prepared[hp hr]].
  destruct(IotaRunFacts.prepared_success mode(fullOps calls)env d(toConstantVal B.quotIndStored)4 4
    [E.indRule][u][A;R;motive;f;major]prepared reduct hr)
    as[cj[us[cvj[np[nf[rl[hh[hfind[hrl[hlen[hfire hout]]]]]]]]]]].
  destruct(IotaRunFacts.selected_rule_stored [E.indRule]cj rl hrl)as[hin he].
  destruct hin as[<-|[]];change(quotMkName=cj)in he;subst cj.
  rewrite find_mk in hfind;inversion hfind;subst cvj np nf.
  change(length(getAppArgs prepared)=3)in hlen.
  destruct(getAppArgs prepared)as[|A' args]eqn:ha;[discriminate|].
  destruct args as[|R' args];[discriminate|];destruct args as[|a args];[discriminate|].
  destruct args;[|discriminate].
  assert(hshape:prepared=mkAppN(EConst quotMkName us)[A';R';a]).
  { pose proof(mkAppN_getApp prepared)as he;rewrite hh,ha in he;exact(eq_sym he). }
  change(reduct=mkAppN(SourceQuotIndReduction.rhs u)[A;R;motive;f;a])in hout;subst reduct.
  set(prefix:=mkAppN(EConst quotIndName[u])[A;R;motive;f])in *.
  assert(hfapp:Frame d(EApp prefix major))by exact hf.
  apply SourceReduction.frame_app in hfapp as[hfp hfm].
  destruct(preparation major prepared hp hfm)as[hfprepared[hsub hsem]].
  split.
  - apply SourceSpines.frame;split.
    + apply SourceConstants.closed_frame;exact(proj1(SourceQuotIndReduction.rhs_closed u))||exact(proj2(SourceQuotIndReduction.rhs_closed u)).
    + apply SourceSpines.frame in hfp as[_ hprefix].
      rewrite hshape in hfprepared;apply SourceSpines.frame in hfprepared as[_ hfields].
      change(Forall(Frame d)([A;R;motive;f]++[a]));apply Forall_app;split;[exact hprefix|].
      constructor;[apply(proj1(Forall_forall _ _)hfields);simpl;tauto|constructor].
  - split.
    + intros l hl;apply SourceSpines.leaves in hl;destruct hl as[hh'|[x[hx hl]]].
      * rewrite(SourceConstants.closed_leaves _ (proj1(SourceQuotIndReduction.rhs_closed u)))in hh';contradiction.
      * change(In x([A;R;motive;f]++[a]))in hx;apply in_app_iff in hx.
        change(In l(fvarLeaves(EApp prefix major)));apply in_app_iff.
        destruct hx as[hx|[hx|[]]].
        -- left;exact(SourceSpines.arg_sub [A;R;motive;f](EConst quotIndName[u])x hx l hl).
        -- subst x;right;apply hsub;rewrite hshape;exact(SourceSpines.arg_sub [A';R';a](EConst quotMkName us)a
             (or_intror(or_intror(or_introl eq_refl)))l hl).
    + intros gamma rho hc hs hg hw hn;exfalso;apply hn.
      rewrite SourceSpines.reading.
      exact(@QuotIotaSound.ind_spine_is_point V C M H env m find_ind val_ind phi rho u _).
Qed.
End Reduction.
Section Knot.
Import CoreReduction CoreKnot.
Context {V : Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variable(env:Env)(m:EnvModel env)(phi:Name->nat).
Hypothesis find_mk:Env_find env quotMkName=Some B.quotMkRaw.
Hypothesis find_ind:Env_find env quotIndName=Some B.quotIndStored.
Hypothesis val_ind:forall psi,em_cval m quotIndName psi=@Quotients.quotIndV V C M.
Variable(coreMode:CheckMode)(limit:nat).
Hypothesis io_calls:forall fuel d e T,fuel<=limit ->
  inferIO(pureKnot coreMode fuel)env d e=ret T ->SourceClaims.IO env m phi d e T.
Hypothesis whnf_calls:forall fuel d a b,fuel<=limit ->
  whnf(pureKnot coreMode fuel)env d a=ret b ->SourceClaims.Red env m phi d a b.
Theorem actual : forall fuel mode d u A R motive f major reduct,
  fuel<=limit ->verifiedChecks mode=true ->
  runIota mode(majorCalls(pureKnot coreMode fuel))env d
    (mkAppN(EConst quotIndName[u])[A;R;motive;f;major])=ret(Some reduct) ->
  SourceClaims.Red env m phi d(mkAppN(EConst quotIndName[u])[A;R;motive;f;major])reduct.
Proof.
  intros fuel mode d u A R motive f major reduct hf hv hr.
  eapply(@induction V C M H env m phi find_mk find_ind val_ind
    (majorCalls(pureKnot coreMode fuel))mode d);[|exact hr].
  intros a b he;eapply SourceMajorVerified.prepare;
    [exact io_calls|exact whnf_calls|exact hf|exact hv| |exact he].
  intros rl [<-|[]];reflexivity.
Qed.
End Knot.
End SourceQuotIndPreparedReduction.
Print Assumptions SourceQuotIndPreparedReduction.actual.
