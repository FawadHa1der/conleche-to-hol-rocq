(** Cached application-spine simulation under scoped recursive-call
    contracts. Every intermediate query is framed, every successor keeps
    CSOK, and a common pure fuel is constructed from the actual calls. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall ListInstantiation BulkFold
  CoreReduction CoreInference CoreKnot ResultRefinement CoreFuelMonotonicity InferenceRefinement
  SourceFrame SourceReduction SpinalInference CachedState CachedInvariant
  CachedCoreCalls CachedFramedCalls CachedInferenceSpine.
Import ListNotations.
Unset Implicit Arguments.
Module CachedSpineSimulation.
Import BlockInstallation SourceFrame CachedState CachedInvariant ListInstantiation ResultRefinement.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CoreFnsI).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Lemma argument_comparison:forall s d a ta ty v out,CSOK mode env s ->Frame d ta ->Frame d ty ->
  CachedInferenceSpine.defeqArgI r d a ta ty s=ret(v,out) ->
  CSOK mode env out /\exists fuel,CoreInference.defeqArg(CoreKnot.pureKnot mode fuel)env d a ta ty=ret v.
Proof.
  intros s d a ta ty v out hs hta hty hr;unfold CachedInferenceSpine.defeqArgI in hr.
  unfold CoreInference.defeqArg;destruct(CoreInference.isEagerReduce a).
  - exact(CachedFramedCalls.eagerComparison mode env r calls s d ta ty hs hta hty v out hr).
  - exact(CachedFramedCalls.comparison mode env r calls s d ta ty hs hta hty v out hr).
Qed.
Lemma argument:forall full s d a ty out,CSOK mode env s ->Frame d a ->Frame d ty ->
  CachedInferenceSpine.checkArgI full r d a ty s=ret(tt,out) ->
  CSOK mode env out /\exists fuel,
    SpinalInference.checkArg full(SpinalInference.view full(CoreKnot.pureKnot mode fuel))env d a ty=ret tt.
Proof.
  intros full s d a ty out hs ha ht hr;destruct full.
  - cbn[CachedInferenceSpine.checkArgI]in hr;unfold bindC in hr.
    apply bind_ok in hr as[[ta post][hi hr]];cbn[fst snd]in hr.
    apply bind_ok in hr as[[ok post'][he hr]];cbn[fst snd]in hr.
    destruct ok;[|discriminate];inversion hr;subst post'.
    destruct(CachedFramedCalls.inference mode env r calls s d a hs ha ta post hi)as[hp[hta[fi hfi]]].
    destruct(argument_comparison post d a ta ty true out hp hta ht he)as[ho[fe hfe]].
    split;[exact ho|exists(Nat.max fi fe)];cbn[SpinalInference.checkArg SpinalInference.view].
    rewrite(full_refines _ _(CoreFuelMonotonicity.all_slots fi(Nat.max fi fe)(Nat.le_max_l fi fe)mode)env d a ta hfi).
    cbn[bind ret].
    assert(hcmp:CoreInference.defeqArg(CoreKnot.pureKnot mode(Nat.max fi fe))env d a ta ty=ret true).
    { eapply InferenceRefinement.argument;[apply CoreFuelMonotonicity.all_slots;apply Nat.le_max_r|exact hfe]. }
    rewrite hcmp;reflexivity.
  - inversion hr;subst;split;[exact hs|exists 0;reflexivity].
Qed.
Lemma argument_mono:forall full d a ty f g,f<=g ->forall v,
  SpinalInference.checkArg full(SpinalInference.view full(CoreKnot.pureKnot mode f))env d a ty=ret v ->
  SpinalInference.checkArg full(SpinalInference.view full(CoreKnot.pureKnot mode g))env d a ty=ret v.
Proof. intros full d a ty f g h;apply SpinalInference.argument_refines;apply SpinalInference.view_refines;apply CoreFuelMonotonicity.all_slots;exact h. Qed.
Lemma bulk_mono:forall full d ty acc args f g,f<=g ->forall v,
  SpinalInference.bulk full(SpinalInference.view full(CoreKnot.pureKnot mode f))env d ty acc args=ret v ->
  SpinalInference.bulk full(SpinalInference.view full(CoreKnot.pureKnot mode g))env d ty acc args=ret v.
Proof. intros full d ty acc args f g h;apply SpinalInference.bulk_refines;apply SpinalInference.view_refines;apply CoreFuelMonotonicity.all_slots;exact h. Qed.
Lemma next_frame:forall d dom body acc a,Frame d(instantiateList(EForall dom body)acc 0) ->Frame d a ->
  Frame d(instantiateList body(a::acc)0).
Proof.
  intros d dom body acc a ht ha;rewrite BulkFold.forall_node in ht.
  apply SourceReduction.frame_pi in ht as[hd[hw[hb hl]]].
  rewrite BulkFold.cons;apply frame_instantiate;assumption.
Qed.
Theorem spine:forall args full s d ty acc v out,
  CSOK mode env s ->Frame d(instantiateList ty(rev acc)0) ->Forall(Frame d)args ->
  CachedInferenceSpine.inferSpine full r d ty acc args s=ret(v,out) ->
  CSOK mode env out /\Frame d v /\exists fuel,
    SpinalInference.bulk full(SpinalInference.view full(CoreKnot.pureKnot mode fuel))env d ty(rev acc)args=ret v.
Proof.
  induction args as[|a args ih];intros full s d ty acc v out hs ht hargs hr.
  - rewrite CachedInferenceSpine.nil_run in hr;inversion hr;subst.
    split;[exact hs|split;[exact ht|exists 0;reflexivity]].
  - inversion hargs as[|? ? ha hrest];subst.
    assert(other:forall term,(forall dom body,term<>EForall dom body) ->
      Frame d(instantiateList term(rev acc)0) ->
      CachedInferenceSpine.inferSpine full r d term acc(a::args)s=ret(v,out) ->
      CSOK mode env out /\Frame d v /\exists fuel,
      SpinalInference.bulk full(SpinalInference.view full(CoreKnot.pureKnot mode fuel))env d term(rev acc)(a::args)=ret v).
    { intros term hn hterm hrun;rewrite CachedInferenceSpine.other_run in hrun by exact hn.
      unfold bindC in hrun;apply bind_ok in hrun as[[w post][hw hrun]];cbn[fst snd]in hrun.
      destruct(CachedFramedCalls.normal mode env r calls s d(instantiateList term(rev acc)0)hs hterm w post hw)as[hp[hfw[fw hfwrun]]].
      destruct w;try discriminate.
      apply bind_ok in hrun as[[u post'][hc hrun]];destruct u;cbn[fst snd]in hrun.
      destruct(SourceReduction.frame_pi d w1 w2)as[hpi _];destruct(hpi hfw)as[hd rest].
      destruct(argument full post d a w1 post' hp ha hd hc)as[hp'[fc hfc]].
      assert(hnext:Frame d(instantiateList w2(rev[a])0)).
      { apply(next_frame d w1 w2[]a);assumption. }
      destruct(ih full post' d w2[a]v out hp' hnext hrest hrun)as[ho[hfv[fr hfr]]].
      split;[exact ho|split;[exact hfv|]].
      exists(Nat.max fw(Nat.max fc fr)).
      assert(hwr:CoreReduction.whnf(CoreKnot.pureKnot mode(Nat.max fw(Nat.max fc fr)))env d(instantiateList term(rev acc)0)=ret(EForall w1 w2)).
      { eapply normal_refines;[apply CoreFuelMonotonicity.all_slots;apply Nat.le_max_l|exact hfwrun]. }
      assert(hcr:SpinalInference.checkArg full(SpinalInference.view full(CoreKnot.pureKnot mode(Nat.max fw(Nat.max fc fr))))env d a w1=ret tt).
      { exact(argument_mono full d a w1 fc(Nat.max fw(Nat.max fc fr))ltac:(lia)tt hfc). }
      assert(hrr:SpinalInference.bulk full(SpinalInference.view full(CoreKnot.pureKnot mode(Nat.max fw(Nat.max fc fr))))env d w2[a]args=ret v).
      { exact(bulk_mono full d w2[a]args fr(Nat.max fw(Nat.max fc fr))ltac:(lia)v hfr). }
      destruct term;try(exfalso;apply(hn term1 term2);reflexivity);
        cbn[SpinalInference.bulk];destruct full;cbn[SpinalInference.view CoreReduction.ioView CoreReduction.whnf]in *;
        rewrite hwr;cbn[bind ret];rewrite hcr;exact hrr. }
    destruct ty;try(apply other;[intros;discriminate|exact ht|exact hr]).
    rewrite CachedInferenceSpine.pi_run in hr;unfold bindC in hr.
    apply bind_ok in hr as[[u post][hc hr]];destruct u;cbn[fst snd]in hr.
    pose proof ht as hpi;rewrite BulkFold.forall_node in hpi.
    apply SourceReduction.frame_pi in hpi as[hd rest].
    destruct(argument full s d a(instantiateList ty1(rev acc)0)post hs ha hd hc)as[hp[fc hfc]].
    assert(hnext:Frame d(instantiateList ty2(rev(acc++[a]))0)).
    { rewrite rev_app_distr;cbn[rev app];apply(next_frame d ty1 ty2(rev acc)a);assumption. }
    destruct(ih full post d ty2(acc++[a])v out hp hnext hrest hr)as[ho[hfv[fr hfr]]].
    split;[exact ho|split;[exact hfv|exists(Nat.max fc fr)]].
    cbn[SpinalInference.bulk];rewrite(argument_mono full d a(instantiateList ty1(rev acc)0)fc(Nat.max fc fr)(Nat.le_max_l fc fr)tt hfc).
    cbn[bind ret];rewrite rev_app_distr in hfr;cbn[rev app]in hfr.
    exact(bulk_mono full d ty2(a::rev acc)args fr(Nat.max fc fr)(Nat.le_max_r fc fr)v hfr).
Qed.
Definition application(full:bool)d f args:CheckCM Expr:=
  bindC((if full then CachedCoreCalls.infer r else CachedCoreCalls.inferIO r)d f)
    (fun ty=>CachedInferenceSpine.inferSpine full r d ty[]args).
Theorem application_reproduced:forall full s d f args v out,
  CSOK mode env s ->Frame d f ->Forall(Frame d)args ->
  application full d f args s=ret(v,out) ->
  CSOK mode env out /\Frame d v /\exists fuel,
    CoreReduction.infer(SpinalInference.view full(CoreKnot.pureKnot mode fuel))env d(mkAppN f args)=ret v.
Proof.
  intros full s d f args v out hs hf hargs hr;unfold application,bindC in hr.
  apply bind_ok in hr as[[ty post][hi hr]];cbn[fst snd]in hr.
  assert(head:CSOK mode env post /\Frame d ty /\exists fuel,
    CoreReduction.infer(SpinalInference.view full(CoreKnot.pureKnot mode fuel))env d f=ret ty).
  { destruct full.
    - exact(CachedFramedCalls.inference mode env r calls s d f hs hf ty post hi).
    - exact(CachedFramedCalls.inferenceIO mode env r calls s d f hs hf ty post hi). }
  destruct head as[hp[ht[ff hff]]].
  destruct(spine args full post d ty[]v out hp ht hargs hr)as[ho[hv[sf hsf]]].
  split;[exact ho|split;[exact hv|]].
  exact(SpinalInference.bulk_reproduced full mode env d sf args f ty v ff hff hsf).
Qed.
End Simulation.
End CachedSpineSimulation.
Print Assumptions CachedSpineSimulation.spine.
Print Assumptions CachedSpineSimulation.application_reproduced.
