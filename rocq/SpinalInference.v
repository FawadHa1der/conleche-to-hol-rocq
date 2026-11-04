(** The optimized full/IO application telescope and its single-argument
    reference. Syntactic Pi nodes skip normalization only after proving that
    the actual pure knot returns that same Pi. Fuel witnesses may increase
    as the application spine is rebuilt. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall ListInstantiation BulkFold
  CoreReduction CoreInference CoreKnot CoreRigid ResultRefinement CoreFuelMonotonicity.
Import ListNotations.
Unset Implicit Arguments.
Module SpinalInference.
Import BlockInstallation CoreReduction CoreKnot ListInstantiation ResultRefinement.
Local Opaque whnfLoopFuel whnfCoreLoopFuel checkFuel.
Definition view(full:bool)(r:Calls):=if full then r else ioView r.
Definition checkArg(full:bool)r env d a ty:Result unit:=
  if full then ta<-infer r env d a;;ok<-CoreInference.defeqArg r env d a ta ty;;
    guard ok Invalid ParameterMismatch else ret tt.
Definition step full r env d tf a:Result Expr:=
  w<-whnf r env d tf;;match w with
  |EForall ty body=>checkArg full r env d a ty;;ret(instantiate1 body a 0)
  |_=>fail Invalid FormerTelescope end.
Fixpoint chain full r env d ty args:Result Expr:=match args with
  |[]=>ret ty|a::args=>next<-step full r env d ty a;;chain full r env d next args end.
Fixpoint bulk full r env d ty acc args:Result Expr:=match args with
  |[]=>ret(instantiateList ty acc 0)
  |a::args=>match ty with
    |EForall dom body=>checkArg full r env d a(instantiateList dom acc 0);;
      bulk full r env d body(a::acc)args
    |_=>w<-whnf r env d(instantiateList ty acc 0);;match w with
      |EForall dom body=>checkArg full r env d a dom;;bulk full r env d body[a]args
      |_=>fail Invalid FormerTelescope end end end.
Theorem bulk_chain:forall full r env d,
  (forall A B,whnf r env d(EForall A B)=ret(EForall A B)) ->
  forall args ty acc,bulk full r env d ty acc args=
    chain full r env d(instantiateList ty acc 0)args.
Proof.
  intros full r env d hr args;induction args as[|a args ih];intros ty acc;[reflexivity|].
  destruct ty;cbn[bulk chain];unfold step.
  all:try(rewrite BulkFold.forall_node,hr;cbn[bind ret]).
  all:try(match goal with|-context[whnf ?rr ?en ?dep ?e]=>destruct(whnf rr en dep e)as[error|w];[reflexivity|destruct w;cbn[bind ret];try reflexivity]end).
  all:match goal with|-context[checkArg ?fl ?rr ?en ?dep ?arg ?e]=>destruct(checkArg fl rr en dep arg e);[reflexivity|]end.
  all:cbn[bind ret];rewrite ih,BulkFold.cons;reflexivity.
Qed.
Local Transparent whnfLoopFuel.
Lemma loop_positive:exists n,whnfLoopFuel=S n.
Proof.
  exists(Nat.pred whnfLoopFuel);unfold whnfLoopFuel;rewrite Nat.succ_pred_pos;[reflexivity|].
  pose proof(Nat.pow_nonzero 2 62 ltac:(discriminate));lia.
Qed.
Local Opaque whnfLoopFuel.
Theorem pure_pi:forall mode fuel env d A B,
  whnf(pureKnot mode(S(S fuel)))env d(EForall A B)=ret(EForall A B).
Proof.
  intros;change(whnfBody(pureKnot mode(S fuel))env d(EForall A B)=ret(EForall A B)).
  unfold whnfBody;destruct loop_positive as[n hn];rewrite hn;cbn[whnfLoop];unfold whnfStep.
  rewrite CoreRigid.core_rigid by reflexivity;cbn[bind ret].
  rewrite CoreRigid.native_none by reflexivity;reflexivity.
Qed.
Theorem pure_bulk_chain:forall full mode fuel env d args ty acc,
  bulk full(view full(pureKnot mode(S(S fuel))))env d ty acc args=
    chain full(view full(pureKnot mode(S(S fuel))))env d(instantiateList ty acc 0)args.
Proof. intros;apply bulk_chain;intros;destruct full;apply pure_pi. Qed.
Lemma application_body:forall full mode fuel env d f a,
  infer(view full(pureKnot mode(S fuel)))env d(EApp f a)=
    (tf<-infer(view full(pureKnot mode fuel))env d f;;
      step full(view full(pureKnot mode fuel))env d tf a).
Proof. intros[];reflexivity. Qed.
Lemma view_refines:forall full p q,CallsRefine p q ->CallsRefine(view full p)(view full q).
Proof. intros[]p q h;[exact h|apply io_view_refines;exact h]. Qed.
Lemma argument_refines:forall full p q,CallsRefine p q ->forall env d a ty,
  Refines(checkArg full p env d a ty)(checkArg full q env d a ty).
Proof. intros;unfold checkArg,CoreInference.defeqArg;steps. Qed.
Lemma step_refines:forall full p q,CallsRefine p q ->forall env d tf a,
  Refines(step full p env d tf a)(step full q env d tf a).
Proof. intros;unfold step,checkArg,CoreInference.defeqArg;steps. Qed.
Lemma bulk_refines:forall full p q,CallsRefine p q ->forall args env d ty acc,
  Refines(bulk full p env d ty acc args)(bulk full q env d ty acc args).
Proof.
  intros full p q h args;induction args;intros;cbn[bulk].
  - apply reflexive.
  - unfold checkArg,CoreInference.defeqArg;steps.
Qed.
Theorem application_run:forall full mode env d f tf a out ff sf,
  infer(view full(pureKnot mode ff))env d f=ret tf ->
  step full(view full(pureKnot mode sf))env d tf a=ret out ->
  infer(view full(pureKnot mode(S(Nat.max ff sf))))env d(EApp f a)=ret out.
Proof.
  intros full mode env d f tf a out ff sf hf hs;rewrite application_body.
  rewrite(full_refines _ _(view_refines full _ _(CoreFuelMonotonicity.all_slots ff(Nat.max ff sf)(Nat.le_max_l ff sf)mode))env d f tf hf).
  cbn[bind ret];eapply step_refines;[apply view_refines;apply CoreFuelMonotonicity.all_slots;apply Nat.le_max_r|exact hs].
Qed.
Theorem chain_run:forall full mode env d sf args f tf out,
  (exists ff,infer(view full(pureKnot mode ff))env d f=ret tf) ->
  chain full(view full(pureKnot mode sf))env d tf args=ret out ->
  exists fuel,infer(view full(pureKnot mode fuel))env d(mkAppN f args)=ret out.
Proof.
  intros full mode env d sf args;induction args as[|a args ih];intros f tf out[ff hf]hr.
  - inversion hr;subst;exists ff;exact hf.
  - cbn[chain]in hr;apply bind_ok in hr as[next[hs hr]].
    apply(ih(EApp f a)next out);[eexists;eapply application_run;eassumption|exact hr].
Qed.
Theorem bulk_run:forall full mode env d fuel args f tf out ff,
  infer(view full(pureKnot mode ff))env d f=ret tf ->
  bulk full(view full(pureKnot mode(S(S fuel))))env d tf[]args=ret out ->
  exists f',infer(view full(pureKnot mode f'))env d(mkAppN f args)=ret out.
Proof. intros;rewrite pure_bulk_chain in H0;eapply chain_run;[eexists;exact H|exact H0]. Qed.
Theorem bulk_reproduced:forall full mode env d sf args f tf out ff,
  infer(view full(pureKnot mode ff))env d f=ret tf ->
  bulk full(view full(pureKnot mode sf))env d tf[]args=ret out ->
  exists f',infer(view full(pureKnot mode f'))env d(mkAppN f args)=ret out.
Proof.
  intros;apply(bulk_run full mode env d sf args f tf out ff H).
  exact(bulk_refines full _ _(view_refines full _ _
    (CoreFuelMonotonicity.all_slots sf(S(S sf))ltac:(lia)mode))args env d tf[]out H0).
Qed.
End SpinalInference.
Print Assumptions SpinalInference.bulk_reproduced.
