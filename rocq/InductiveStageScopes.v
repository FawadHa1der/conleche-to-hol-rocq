(** Actual inductive installation preserves the source declaration-scope
    invariant through former, constructor and generated recursor batches.
    These statements concern checked stored signatures; no semantic model
    conclusion or generated-rule equation is a premise. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockRecursorFacts
  FormerCheckFacts ConstructorGroupFacts CtorCheckFacts FlatConstructorInstall SourceConstants SourceScopes SourceDeclaration.
Import ListNotations.
Unset Implicit Arguments.
Module InductiveStageScopes.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Definition CVScoped cv:=SourceConstants.ClosedWithParams(cv_lparams cv)(cv_type cv).
Lemma generated_scoped:forall ops env cv,BlockRecursorFacts.ConstantChecked ops env cv->CVScoped cv.
Proof.
  intros ops env cv[_[_[_[hb[hf[hl hr]]]]]];split;[exact hl|split;[exact hf|]].
  pose proof(FlatConstructorInstallation.bvarBound_guard _ _ hb);lia.
Qed.
Lemma formers_cons:forall p isRec cvs i env,SourceScopes.Scoped env->Forall CVScoped cvs->
  SourceScopes.Scoped(InductiveBlocks.consBlockInds p isRec cvs i env).
Proof.
  intros p isRec cvs;induction cvs;intros i env hs hc;cbn[InductiveBlocks.consBlockInds];[exact hs|].
  inversion hc as[|? ? hh ht];subst;apply IHcvs;[apply SourceScopes.cons;[exact hs|split;[exact hh|intros v hv;discriminate]]|exact ht].
Qed.
Theorem formers:forall ops env p isRec env' cvs p',SourceScopes.Scoped env->
  checkBlockInds ops env p isRec=ret(env',(cvs,p'))->SourceScopes.Scoped env'.
Proof.
  intros ops env p isRec env' cvs p' hs hr.
  destruct(FormerCheckFacts.checkBlockInds_runs _ _ _ _ _ _ _ hr)as[ms[members[cv[s[qs[hms[hc[hqs[ha[hcv[hp he]]]]]]]]]]].
  rewrite he;apply formers_cons;[exact hs|].
  apply Forall_forall;intros v hv;apply In_nth_error in hv as[j hj].
  destruct(proj2(proj2(proj2(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ hr)))j v hj)as[member[hm[ht hsort]]].
  exact(SourceDeclaration.checked_scope _ _ _(proj1(proj2(proj2(checkBlockTele_shape _ _ _ _ _ _ ht))))).
Qed.
Lemma sum_cons:forall np cs env,SourceScopes.Scoped env->Forall(fun ca=>CVScoped(fst ca))cs->
  SourceScopes.Scoped(InductiveBlocks.consSumCtors np cs env).
Proof.
  intros np cs;induction cs as[|[cv nf]cs ih];intros env hs hc;cbn[InductiveBlocks.consSumCtors];[exact hs|].
  inversion hc as[|? ? hh ht];subst;apply ih;[apply SourceScopes.cons;[exact hs|split;[exact hh|intros v hv;discriminate]]|exact ht].
Qed.
Lemma constructors_cons:forall np css env,SourceScopes.Scoped env->Forall(Forall(fun ca=>CVScoped(fst ca)))css->
  SourceScopes.Scoped(InductiveBlocks.consBlockCtors np css env).
Proof.
  intros np css;induction css;intros env hs hc;cbn[InductiveBlocks.consBlockCtors];[exact hs|].
  inversion hc as[|? ? hh ht];subst;apply IHcss;[apply sum_cons;assumption|exact ht].
Qed.
Theorem checked_sum:forall ops env0 env name lps np ni sort prop large former cs out sortss,
  checkSumCtors ops env0 env name lps np ni sort prop large former cs=ret(out,sortss)->
  Forall(fun ca=>CVScoped(fst ca))out.
Proof.
  intros ops env0 env name lps np ni sort prop large former cs out sortss hr;
    destruct(ConstructorGroupFacts.checkSumCtors_items _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr)as[-> hi].
  apply Forall_forall;intros[cv nf]hc;apply In_nth_error in hc as[j hj];destruct(hi j cv nf hj)as[us[hu ht]].
  destruct(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht)as[_[hc _]].
  exact(SourceDeclaration.checked_scope _ _ _ hc).
Qed.
Theorem checked_constructors:forall ops env0 env p members css sortss,
  checkBlockCtors ops env0 env p members=ret(css,sortss)->Forall(Forall(fun ca=>CVScoped(fst ca)))css.
Proof.
  intros ops env0 env p members;induction members as[|[ms cv]members ih];intros css sortss hr;cbn[checkBlockCtors]in hr.
  - inversion hr;constructor.
  - apply bind_ok in hr as[[cs sorts][hc hr]];apply bind_ok in hr as[[rest srest][ht hr]];inversion hr;subst;
      constructor;[eapply checked_sum;exact hc|exact(ih rest srest ht)].
Qed.
Theorem constructors:forall ops env0 env p members css sortss,SourceScopes.Scoped env->
  checkBlockCtors ops env0 env p members=ret(css,sortss)->
  SourceScopes.Scoped(InductiveBlocks.consBlockCtors(InductiveBlocks.bs_nP p)css env).
Proof. intros;apply constructors_cons;[assumption|eapply checked_constructors;eassumption]. Qed.
Lemma recursors_cons:forall find p i entries env,SourceScopes.Scoped env->Forall(fun e=>CVScoped(fst e))entries->
  SourceScopes.Scoped(consBlockRecsT find p i entries env).
Proof.
  intros find p i entries;revert i;induction entries as[|[cv[major rules]]entries ih];intros i env hs hc;
    cbn[consBlockRecsT];[exact hs|].
  inversion hc as[|? ? hh ht];subst;apply ih;[apply SourceScopes.cons;[exact hs|split;[exact hh|intros v hv;discriminate]]|exact ht].
Qed.
Theorem checked_recursors:forall ops envT envR g k rcs incoming classes gens recOf out,
  classRecTysOk ops envT g k rcs incoming classes=ret gens->
  classRecsRulesOk ops envT envR g recOf gens classes=ret out->Forall(fun e=>CVScoped(fst e))out.
Proof.
  intros ops envT envR g k rcs incoming classes gens recOf out ht hr.
  destruct(BlockRecursorFacts.classRecTysOk_checked _ _ _ _ _ _ _ _ ht)as[hl[hi[hc hgen]]].
  pose proof(proj2(BlockRecursorFacts.classRecsRulesOk_generated _ _ _ _ _ _ _ _ hr))as he;
    rewrite firstn_all2 in he by lia.
  apply Forall_forall;intros e hin;apply(generated_scoped ops envT).
  apply(proj1(Forall_forall _ _)hgen);rewrite <-he;apply in_map;exact hin.
Qed.
Theorem recursors:forall ops envT envR g k rcs incoming classes gens recOf out find p i env,
  SourceScopes.Scoped env->classRecTysOk ops envT g k rcs incoming classes=ret gens->
  classRecsRulesOk ops envT envR g recOf gens classes=ret out->
  SourceScopes.Scoped(consBlockRecsT find p i out env).
Proof. intros;apply recursors_cons;[assumption|eapply checked_recursors;eassumption]. Qed.
End InductiveStageScopes.
Print Assumptions InductiveStageScopes.formers.
Print Assumptions InductiveStageScopes.constructors.
Print Assumptions InductiveStageScopes.recursors.
