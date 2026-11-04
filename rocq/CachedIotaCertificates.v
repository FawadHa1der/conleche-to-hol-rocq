(** Actual cached full-grade constructor-spine certificates. The source's
    bvar accumulator reentry is expanded by one step, preserving the exact
    bulk-cache calls and permitting structural recursion on arguments. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall ListInstantiation BulkFold IotaExecution
  CoreReduction CoreKnot ResultRefinement CoreFuelMonotonicity IotaRefinement
  SourceFrame SourceReduction CachedState CachedInvariant CachedCoreCalls CachedFramedCalls
  CachedBulk CachedSyntaxEffects.
Import ListNotations.
Unset Implicit Arguments.
Module CachedIotaCertificates.
Import BlockInstallation ListInstantiation SourceFrame CachedState CachedInvariant ResultRefinement.
Definition stepI r d(next:Expr->list Expr->CheckCM bool)dom body acc arg:CheckCM bool:=
  bindC(CachedBulk.instListM dom acc 0)(fun dom'=>
  bindC(CachedCoreCalls.infer r d arg)(fun ta=>
  bindC(CachedCoreCalls.defeq r d ta dom')(fun ok=>if ok then next body(arg::acc)else retC false))).
Fixpoint certificates r d ty acc args{struct args}:CheckCM bool:=match args with
  |[]=>retC true|arg::rest=>match ty with
    |EForall dom body=>stepI r d(fun b vs=>certificates r d b vs rest)dom body acc arg
    |EBVar _=>match acc with
      |[]=>retC false|_::_=>bindC(CachedBulk.instListM ty acc 0)(fun ty'=>match ty' with
        |EForall dom body=>stepI r d(fun b vs=>certificates r d b vs rest)dom body[]arg
        |_=>retC false end)end
    |_=>retC false end end.
Definition fullI r d ty args:=certificates r d ty[]args.
Theorem bvar_reentry:forall r d i acc arg rest s,acc<>[] ->
  certificates r d(EBVar i)acc(arg::rest)s=
  bindC(CachedBulk.instListM(EBVar i)acc 0)(fun ty=>certificates r d ty[](arg::rest))s.
Proof.
  intros r d i[|x acc]arg rest s h;[contradiction|].
  cbn[certificates];unfold bindC.
  destruct(CachedBulk.instListM(EBVar i)(x::acc)0 s)as[error|[ty post]];[reflexivity|].
  destruct ty;reflexivity.
Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CoreFnsI).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Definition Backed d ty args v:=exists fuel,
  IotaExecution.iotaCertsFull(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env d ty args=ret v.
Lemma certificate_mono:forall f g d ty args v,f<=g ->
  IotaExecution.iotaCertsFull(CoreReduction.checkerOps(CoreKnot.pureKnot mode f))env d ty args=ret v ->
  IotaExecution.iotaCertsFull(CoreReduction.checkerOps(CoreKnot.pureKnot mode g))env d ty args=ret v.
Proof. intros f g d ty args v h;apply IotaRefinement.certificates;apply checker_refines;apply CoreFuelMonotonicity.all_slots;exact h. Qed.
Lemma step_simulation:forall next args d,
  (forall s ty acc v out,CSOK mode env s ->Frame d(instantiateList ty acc 0) ->
    next ty acc s=ret(v,out) ->CSOK mode env out /\Backed d(instantiateList ty acc 0)args v) ->
  forall s dom body acc arg v out,CSOK mode env s ->Frame d(instantiateList(EForall dom body)acc 0) ->Frame d arg ->
  stepI r d next dom body acc arg s=ret(v,out) ->
  CSOK mode env out /\Backed d(instantiateList(EForall dom body)acc 0)(arg::args)v.
Proof.
  intros next args d ih s dom body acc arg v out hs ht ha hr;unfold stepI,bindC in hr.
  apply bind_ok in hr as[[dom' post][hd hr]];cbn[fst snd]in hr.
  apply bind_ok in hr as[[ta post'][hi hr]];cbn[fst snd]in hr.
  apply bind_ok in hr as[[ok post''][he hr]];cbn[fst snd]in hr.
  destruct(CachedSyntaxEffects.bulk mode env s dom acc 0 dom' post hs hd)as[hp hdom];subst dom'.
  rewrite BulkFold.forall_node in ht;apply SourceReduction.frame_pi in ht as[hfd[hw[hb hl]]].
  destruct(CachedFramedCalls.inference mode env r calls post d arg hp ha ta post' hi)as[hp'[hta[fi hfi]]].
  destruct(CachedFramedCalls.comparison mode env r calls post' d ta(instantiateList dom acc 0)hp' hta hfd ok post'' he)as[hp''[fe hfe]].
  destruct ok.
  - assert(hnext:Frame d(instantiateList body(arg::acc)0)).
    { rewrite BulkFold.cons;apply frame_instantiate;assumption. }
    destruct(ih post'' body(arg::acc)v out hp'' hnext hr)as[ho[fr hfr]].
    split;[exact ho|exists(Nat.max fi(Nat.max fe fr))];rewrite BulkFold.forall_node;cbn[IotaExecution.iotaCertsFull CoreReduction.checkerOps opInfer opDefEq].
    rewrite(full_refines _ _(CoreFuelMonotonicity.all_slots fi(Nat.max fi(Nat.max fe fr))(Nat.le_max_l _ _)mode)env d arg ta hfi);cbn[bind ret].
    rewrite(equal_refines _ _(CoreFuelMonotonicity.all_slots fe(Nat.max fi(Nat.max fe fr))ltac:(lia)mode)env d ta(instantiateList dom acc 0)true hfe);cbn[bind ret].
    rewrite <-BulkFold.cons;exact(certificate_mono fr(Nat.max fi(Nat.max fe fr))d(instantiateList body(arg::acc)0)args v ltac:(lia)hfr).
  - inversion hr;subst;split;[exact hp''|exists(Nat.max fi fe)];rewrite BulkFold.forall_node;cbn[IotaExecution.iotaCertsFull CoreReduction.checkerOps opInfer opDefEq].
    rewrite(full_refines _ _(CoreFuelMonotonicity.all_slots fi(Nat.max fi fe)(Nat.le_max_l _ _)mode)env d arg ta hfi);cbn[bind ret].
    rewrite(equal_refines _ _(CoreFuelMonotonicity.all_slots fe(Nat.max fi fe)(Nat.le_max_r _ _)mode)env d ta(instantiateList dom acc 0)false hfe);reflexivity.
Qed.
Theorem simulation:forall args s d ty acc v out,CSOK mode env s ->Frame d(instantiateList ty acc 0) ->Forall(Frame d)args ->
  certificates r d ty acc args s=ret(v,out) ->CSOK mode env out /\Backed d(instantiateList ty acc 0)args v.
Proof.
  induction args as[|arg args ih];intros s d ty acc v out hs ht hargs hr.
  - inversion hr;subst;split;[exact hs|exists 0;reflexivity].
  - inversion hargs as[|? ? ha hrest];subst.
    assert(step:forall s dom body acc v out,CSOK mode env s ->Frame d(instantiateList(EForall dom body)acc 0) ->
      stepI r d(fun b vs=>certificates r d b vs args)dom body acc arg s=ret(v,out) ->
      CSOK mode env out /\Backed d(instantiateList(EForall dom body)acc 0)(arg::args)v).
    { intros; eapply step_simulation;[|exact H|exact H0|exact ha|exact H1].
      intros;eapply ih;eassumption. }
    destruct ty.
    + destruct acc as[|x acc].
      * inversion hr;subst;split;[exact hs|exists 0;reflexivity].
      * cbn[certificates]in hr;unfold bindC at 1 in hr;apply bind_ok in hr as[[ty' post][hb hr]];cbn[fst snd]in hr.
        destruct(CachedSyntaxEffects.bulk mode env s(EBVar n)(x::acc)0 ty' post hs hb)as[hp he].
        rewrite <-he in ht;rewrite <-he;destruct ty';try(inversion hr;subst;split;[exact hp|exists 0;reflexivity]).
        exact(step post ty'1 ty'2[]v out hp ht hr).
    + inversion hr;subst;split;[exact hs|exists 0];rewrite BulkFold.fvar_node;reflexivity.
    + inversion hr;subst;split;[exact hs|exists 0];rewrite BulkFold.sort_node;reflexivity.
    + inversion hr;subst;split;[exact hs|exists 0];rewrite BulkFold.const_node;reflexivity.
    + inversion hr;subst;split;[exact hs|exists 0];rewrite instantiateList_app;reflexivity.
    + inversion hr;subst;split;[exact hs|exists 0];rewrite instantiateList_lam;reflexivity.
    + exact(step s ty1 ty2 acc v out hs ht hr).
    + inversion hr;subst;split;[exact hs|exists 0];rewrite BulkFold.let_node;reflexivity.
    + inversion hr;subst;split;[exact hs|exists 0];rewrite BulkFold.literal_node;reflexivity.
    + inversion hr;subst;split;[exact hs|exists 0];rewrite BulkFold.proj_node;reflexivity.
Qed.
End Simulation.
End CachedIotaCertificates.
Print Assumptions CachedIotaCertificates.simulation.
