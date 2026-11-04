(** Exact internal witnesses of the accepted recursor stage. Generation,
    class order, original constructor order and prefix positions remain
    those computed by genRecCheck; no semantic model is supplied here. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  BlockRecursorFacts ClassCtorFacts ClassOwnMetadata ClassMajorFacts ClassFieldBounds MotiveSlotFacts AcceptedFormerDomains.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedRecursorStages.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Lemma prefix_after:forall g pre,prefixBinders(genWithPrefix g pre)=prefixBinders g.
Proof. intros[]pre;reflexivity. Qed.
Theorem accepted:forall ops env p nested params table rd initial cvs block out,
  genRecCheck ops env p nested params table rd initial cvs block=ret out->
  exists g gens,
  genNumParams g=InductiveBlocks.bs_nP p /\ genParams g=params /\ genSlots g=readSlots rd /\
  genElim g=structElimLevel(InductiveBlocks.bs_elim p)(InductiveBlocks.bs_large p) /\
  classesNfs ops env p(map cv_type cvs)table initial=ret(genClasses g) /\
  classesCtors ops env p(map cv_type cvs)rd(genClasses g)0(genClasses g)=ret(genCtors g) /\
  resultMapM(classFormerTy env cvs)(genClasses g)=ret(genFormerTys g) /\
  prefixBinders g=Some(genPrefix g) /\
  classRecTysOk ops env g(InductiveBlocks.blockK p)(InductiveBlocks.bs_recs p)
    (map InductiveBlocks.rs_cvR(InductiveBlocks.bs_recs p))(readClasses rd)=ret gens /\
  classRecsRulesOk ops env(classFeR p(genClasses g)gens(readClasses rd)env)g
    (classRecOf(readClasses rd)gens)gens(readClasses rd)=ret out.
Proof.
  intros ops env p nested params table rd initial cvs block out hr;unfold genRecCheck in hr.
  apply bind_ok in hr as[[] [hp hr]];apply bind_ok in hr as[stream[hs hr]].
  assert(hstream:stream=map InductiveBlocks.rs_cvR(InductiveBlocks.bs_recs p)).
  { clear hr hp;remember(InductiveBlocks.bs_recs p)as rs;clear Heqrs;revert stream hs.
    induction rs;intros stream hs;cbn[classStreamRecs]in hs;[inversion hs;reflexivity|].
    apply bind_ok in hs as[[] [hc hs]];apply bind_ok in hs as[rest[ht hs]];inversion hs;subst;cbn[map];f_equal;exact(IHrs rest ht). }
  subst stream;apply bind_ok in hr as[[] [hk hr]];apply bind_ok in hr as[[] [he hr]].
  apply bind_ok in hr as[ms[hm hr]];apply bind_ok in hr as[ctors[hc hr]];apply bind_ok in hr as[[] [hn hr]].
  apply bind_ok in hr as[tys[ht hr]];apply bind_ok in hr as[pre[hpre hr]];apply bind_ok in hr as[gens[hgen hr]].
  apply unwrap_ok in hpre.
  exists(genWithPrefix(mkClassGen(InductiveBlocks.bs_nP p)params ms tys(readSlots rd)ctors
    (structElimLevel(InductiveBlocks.bs_elim p)(InductiveBlocks.bs_large p))[])pre),gens.
  repeat split;try exact hm;try exact hc;try exact ht;try exact hgen;try exact hr;try reflexivity.
  rewrite prefix_after;exact hpre.
Qed.
Theorem classes_ctor_runs:forall ops env p tys rd ms start targets out,
  classesCtors ops env p tys rd ms start targets=ret out->
  length out=length targets /\ forall c target,nth_error targets c=Some target->
  exists xs,nth_error out c=Some xs /\ classCtorsOf ops env p tys rd ms(start+c)(majorCtors target)=ret xs.
Proof.
  intros ops env p tys rd ms start targets;revert start;induction targets;intros start out hr;cbn[classesCtors]in hr.
  - inversion hr;subst;split;[reflexivity|intros[|c]target hc;discriminate].
  - apply bind_ok in hr as[xs[hxs hr]];apply bind_ok in hr as[rest[hrest hr]];inversion hr;subst out.
    destruct(IHtargets(S start)rest hrest)as[hlen hrows];split;[cbn[length];lia|].
    intros[|c]target hc;cbn[nth_error]in hc|-*.
    + inversion hc;subst;exists xs;split;[reflexivity|rewrite Nat.add_0_r;exact hxs].
    + destruct(hrows c target hc)as[ys[hy hyRun]];exists ys;split;[exact hy|replace(start+S c)with(S start+c)by lia;exact hyRun].
Qed.
Lemma ctor_value:forall ops env p tys rd ms c ca x,classCtorOf ops env p tys rd ms c ca=ret x->ctorVal x=fst ca.
Proof.
  intros ops env p tys rd ms c ca x hr.
  destruct(ClassCtorFacts.classCtorOf_read _ _ _ _ _ _ _ _ _ hr)as[e[pos[ihs[fvs[tail[ks[tyd hread]]]]]]].
  destruct hread as[_[_[_[_[_[_[_ ->]]]]]]];reflexivity.
Qed.
Theorem ctor_names:forall ops env p tys rd ms c cs xs,classCtorsOf ops env p tys rd ms c cs=ret xs->
  map(fun x=>cv_name(ctorVal x))xs=map(fun ca=>cv_name(fst ca))cs.
Proof.
  intros ops env p tys rd ms c cs;induction cs;intros xs hr;cbn[classCtorsOf resultMapM]in hr.
  - inversion hr;reflexivity.
  - apply bind_ok in hr as[x[hx hr]];apply bind_ok in hr as[rest[ht hr]];inversion hr;subst xs;cbn[map].
    rewrite(ctor_value _ _ _ _ _ _ _ _ _ hx),(IHcs rest ht);reflexivity.
Qed.
Theorem own_constructor:forall ops env p tys rd ms classctors ctors params,
  Forall(ClassOwnMetadata.Own p ctors params)ms->classesCtors ops env p tys rd ms 0 ms=ret classctors->
  forall c m cs j cv nf,majorMember(nth c ms defaultMajor)=Some m->nth_error ctors m=Some cs->nth_error cs j=Some(cv,nf)->
  exists xs x pos ihs,nth_error classctors c=Some xs /\ nth_error xs j=Some x /\
  classCtorOf ops env p tys rd ms c(cv,nf)=ret x /\
  classMinorSlot rd c(cv_name(ctorVal x))=ret(pos,ihs) /\
  map(fun x=>cv_name(ctorVal x))xs=map(fun ca=>cv_name(fst ca))cs.
Proof.
  intros ops env p tys rd ms classctors ctors params ho hr c m cs j cv nf hm hcs hj.
  assert(hc:c<length ms).
  { destruct(Nat.lt_ge_cases c(length ms));[assumption|rewrite nth_overflow in hm by assumption;discriminate]. }
  pose proof ho as hown;rewrite Forall_forall in hown;specialize(hown _ (nth_In ms defaultMajor hc)m hm).
  destruct hown as[_[_[_[_[_[hctors _]]]]]].
  destruct(proj2(classes_ctor_runs _ _ _ _ _ _ _ _ _ hr)c _(nth_error_nth' ms defaultMajor hc))as[xs[hxs hx]].
  cbn[Nat.add]in hx;rewrite hctors,(nth_error_nth _ _ []hcs)in hx.
  destruct(proj2(AcceptedFormerDomains.map_runs _ _ _ _ _ hx)j _ hj)as[x[hxj hrun]].
  destruct(ClassCtorFacts.classCtorOf_read _ _ _ _ _ _ _ _ _ hrun)as[e[pos[ihs[fvs[tail[ks[tyd hread]]]]]]].
  destruct hread as[_[_[hminor _]]].
  exists xs,x,pos,ihs;repeat split;try assumption.
  - rewrite(ctor_value _ _ _ _ _ _ _ _ _ hrun);exact hminor.
  - exact(ctor_names _ _ _ _ _ _ _ _ _ hx).
Qed.
Theorem member_motive:forall ops classenv env p params ctors rd initial tys table ms k,
  checkBlockClasses ops classenv p params ctors=ret(rd,initial)->classesNfs ops env p tys table initial=ret ms->
  ClassMajorFacts.Coverage k ms->forall m,m<k->exists c s,majorMember(nth c ms defaultMajor)=Some m /\ motiveSlot rd c=Some s.
Proof.
  intros ops classenv env p params ctors rd initial tys table ms k hc hn hcov m hm.
  destruct(ClassMajorFacts.coverage_position k ms hcov m hm)as[c[major[hmajor[ht hu]]]].
  assert(hc':c<length ms)by(apply nth_error_Some;rewrite hmajor;discriminate).
  destruct(ClassFieldBounds.checked_bounds _ _ _ _ _ _ _ hc)as[hlen rest].
  rewrite(ClassFieldBounds.classesNfs_length _ _ _ _ _ _ _ hn),hlen in hc'.
  destruct(MotiveSlotFacts.motiveSlot_exists rd c hc')as[s hs];exists c,s;split;[rewrite(nth_error_nth _ _ defaultMajor hmajor);exact ht|exact hs].
Qed.
End AcceptedRecursorStages.
Print Assumptions AcceptedRecursorStages.accepted.
Print Assumptions AcceptedRecursorStages.own_constructor.
