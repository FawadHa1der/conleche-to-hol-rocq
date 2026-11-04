(** Actual compiler-trust/ofReduce dispatcher branches construct models
    and preserve both the source checker and reduce-certificate invariants. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics EnvExtend
  EnvironmentGrowth BlockInstall CoreReduction CoreKnot SourceKnot SourceCheckDecl
  SourceAxiomPins SourceTrustStage SourcePartialInvariant SourceAxiomInvariant SourceReduceInvariant.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTrustedAxiom.
Import BlockInstallation CoreReduction CoreKnot.
Module T:=SourceTrustStage.
Definition Names:=[T.trustCompilerName;T.ofReduceNatName;T.ofReduceBoolName].
Lemma not_reduce : forall n,Name_mem n Names=true ->Name_mem n T.reduceOpNames=false.
Proof.
  intros n hn;cbn[Names Name_mem]in hn.
  repeat(rewrite orb_true_iff in hn;destruct hn as[hn|hn]);try discriminate;
    apply Name_eqb_eq in hn;subst n;reflexivity.
Qed.
Theorem run : forall ops env header out,Name_mem(cv_name header)Names=true ->
  SourceCheckDecl.axiom ops env header=ret out ->
  checkConstantVal ops env header=ret tt /\out=mkEnv(CIAxiom header::env_consts env)(env_tables env) /\
  ((cv_name header=T.trustCompilerName /\T.trustCompilerOk env header=true) \/
   ((cv_name header=T.ofReduceNatName \/cv_name header=T.ofReduceBoolName) /\T.ofReduceAxOk env header=true)).
Proof.
  intros ops env header out hn hr;cbn[Names Name_mem]in hn.
  repeat(rewrite orb_true_iff in hn;destruct hn as[hn|hn]);try discriminate;
    apply Name_eqb_eq in hn;
    unfold SourceCheckDecl.axiom in hr;rewrite hn in hr;
    assert(hstd:SourceAxiomPins.stdAxiomOk env header=false)by(unfold SourceAxiomPins.stdAxiomOk;rewrite hn;reflexivity);
    rewrite hstd in hr.
  - change((checkConstantVal ops env header;;if T.trustCompilerOk env header then
      ret(mkEnv(CIAxiom header::env_consts env)(env_tables env))else fail Unsupported CoreReductionUnsupported)=ret out)in hr.
    apply bind_ok in hr as[[][hc hr]];destruct(T.trustCompilerOk env header)eqn:ht;[|discriminate].
    inversion hr;subst out;repeat split;auto.
  - change((checkConstantVal ops env header;;if T.ofReduceAxOk env header then
      ret(mkEnv(CIAxiom header::env_consts env)(env_tables env))else fail Unsupported CoreReductionUnsupported)=ret out)in hr.
    apply bind_ok in hr as[[][hc hr]];destruct(T.ofReduceAxOk env header)eqn:ht;[|discriminate].
    inversion hr;subst out;split;[exact hc|split;[reflexivity|right;split;auto]].
  - change((checkConstantVal ops env header;;if T.ofReduceAxOk env header then
      ret(mkEnv(CIAxiom header::env_consts env)(env_tables env))else fail Unsupported CoreReductionUnsupported)=ret out)in hr.
    apply bind_ok in hr as[[][hc hr]];destruct(T.ofReduceAxOk env header)eqn:ht;[|discriminate].
    inversion hr;subst out;split;[exact hc|split;[reflexivity|right;split;auto]].
Qed.
Lemma stored_reflect : forall env header,
  Name_mem(cv_name header)T.reduceOpNames=false ->forall c,Name_mem c T.reduceOpNames=true ->
  T.reduceStoredOk(mkEnv(CIAxiom header::env_consts env)(env_tables env))c=true ->T.reduceStoredOk env c=true.
Proof.
  intros env header hn c hc hs;unfold T.reduceStoredOk in *.
  destruct(Env_find(mkEnv(CIAxiom header::env_consts env)(env_tables env))c)as[ci|]eqn:hf;[|discriminate].
  destruct(Env_find_prepend_inv env(CIAxiom header)ci c hf)as[[he hci]|[hne hold]].
  - change(c=cv_name header)in he;subst c;rewrite hn in hc;discriminate.
  - rewrite hold;exact hs.
Qed.
Lemma reduce_name : forall n,Name_mem(T.ofReduceOp n)T.reduceOpNames=true.
Proof. intro n;unfold T.ofReduceOp;destruct(Name_eqb n T.ofReduceNatName);reflexivity. Qed.
Section Models.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Theorem step : forall fuel mode env(m:EnvModel env)header out,
  SourcePartialInvariant.Holds C M H env m ->SourceReduceInvariant.Certified env m ->
  verifiedChecks mode=true ->Name_mem(cv_name header)Names=true ->
  SourceCheckDecl.axiom(checkerOps(pureKnot mode fuel))env header=ret out ->
  exists outModel:EnvModel out,SourcePartialInvariant.Holds C M H out outModel /\
    SourceReduceInvariant.Certified out outModel /\EnvironmentGrowth.Grows env(em_cval m)out(em_cval outModel).
Proof.
  intros fuel mode env m header out old cert verified hn hr.
  destruct(run _ env header out hn hr)as[hc[->[[hname ht]|[hname ht]]]].
  - destruct(SourceAxiomInvariant.trust_compiler C M H env m _ header old hc ht)as[out[ho hg]].
    exists out;split;[exact ho|split;[|exact hg]].
    eapply SourceReduceInvariant.conservative;[exact hg|exact cert|].
    intros c hcn hs;exact(stored_reflect env header(not_reduce _ hn)c hcn hs).
  - assert(hstored:T.reduceStoredOk env(T.ofReduceOp(cv_name header))=true).
    { unfold T.ofReduceAxOk in ht;apply andb_true_iff in ht as[ht _];apply andb_true_iff in ht as[_ ht];exact ht. }
    destruct(cert _ (reduce_name(cv_name header))hstored)as[hres hid].
    destruct(SourceAxiomInvariant.of_reduce C M H env m fuel mode header old verified hc ht hid)as[out[ho hg]].
    exists out;split;[exact ho|split;[|exact hg]].
    eapply SourceReduceInvariant.conservative;[exact hg|exact cert|].
    intros c hcn hs;exact(stored_reflect env header(not_reduce _ hn)c hcn hs).
Qed.
End Models.
End SourceTrustedAxiom.
Print Assumptions SourceTrustedAxiom.step.
