(** Actual auxiliary-rule pins are closed over the runtime prefix.
    Target reading bounds their free variables by the block parameters;
    accepted recursor metadata places that range inside the stored prefix. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  GeneratedPrefixClosed BlockRecursorFacts RecursorBatchFacts StoredRuleSelection.
Import ListNotations.
Unset Implicit Arguments.
Module StoredNestedPins.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Lemma range_free:forall e,fvarRange e=0->hasFvar e=false.
Proof.
  induction e;intro h;cbn[fvarRange hasFvar]in *;try reflexivity;try lia;
    try(rewrite IHe1,IHe2 by lia);try(rewrite IHe3 by lia);try(apply IHe;lia);reflexivity.
Qed.
Lemma abstract_top:forall e k c,fvarRange e<=S k->fvarRange(abstract1 e k c)<=k.
Proof.
  induction e;intros k c h;cbn[fvarRange abstract1]in *;try lia.
  - destruct(n=?k)eqn:he;cbn[fvarRange];[lia|apply Nat.eqb_neq in he;lia].
  - specialize(IHe1 k c);specialize(IHe2 k c);lia.
  - specialize(IHe1 k c);specialize(IHe2 k(S c));lia.
  - specialize(IHe1 k c);specialize(IHe2 k(S c));lia.
  - specialize(IHe1 k c);specialize(IHe2 k c);specialize(IHe3 k(S c));lia.
  - apply IHe;exact h.
Qed.
Lemma prefix_closed:forall k c e,fvarRange e<=k->bvarBound e<=c->
  hasFvar(abstractPrefix k c e)=false /\ bvarBound(abstractPrefix k c e)<=c+k.
Proof.
  induction k;intros c e hf hb;cbn[abstractPrefix].
  - split;[apply range_free;lia|lia].
  - destruct(IHk(S c)(abstract1 e k c)(abstract_top e k c hf)
      (GeneratedPrefixClosed.abstract_bound e k c hb))as[hf' hb'];split;[exact hf'|lia].
Qed.
Definition Params np m:=majorMember m=None->Forall(fun e=>bvarBound e=0 /\ fvarRange e<=np)(majorArgs m).
Theorem target:forall env p ctors pfvs fvs ty m,targetMajorOf env p ctors pfvs fvs ty=ret m->Params(InductiveBlocks.bs_nP p)m.
Proof.
  intros env p ctors pfvs fvs ty m hr hm;unfold targetMajorOf in hr;destruct(getAppFn ty);try discriminate.
  destruct(InductiveBlocks.findNameIdx _ _)as[t|].
  - apply bind_ok in hr as[member[hmember hr]];apply bind_ok in hr as[cs[hcs hr]];apply bind_ok in hr as[[][hg hr]];
      inversion hr;subst m;discriminate.
  - apply bind_ok in hr as[[][hq hr]];apply bind_ok in hr as[[np cs][hc hr]];apply bind_ok in hr as[[][hb hr]];
      apply bind_ok in hr as[[][ho hr]];apply bind_ok in hr as[r[hi hr]];apply bind_ok in hr as[ok[he hr]];
      apply bind_ok in hr as[[][hok hr]];inversion hr;subst m;apply guard_ok in hb as[hb _];
      apply andb_true_iff in hb as[_ hargs];cbn[fst snd]in hargs.
    apply Forall_forall;intros a ha;apply forallb_forall with(x:=a)in hargs;[|exact ha].
    apply andb_true_iff in hargs as[hb hf];apply Nat.eqb_eq in hb;apply Nat.leb_le in hf;split;assumption.
Qed.
Lemma majors:forall ops env p ctors params keys ms,classMajors ops env p ctors params keys=ret ms->
  Forall(Params(InductiveBlocks.bs_nP p))ms.
Proof.
  intros ops env p ctors params keys;induction keys;intros ms hr;cbn[classMajors]in hr.
  - inversion hr;constructor.
  - apply bind_ok in hr as[m[hm hr]];apply bind_ok in hr as[[][hp hr]];apply bind_ok in hr as[rest[ht hr]];
      inversion hr;subst ms;constructor;[exact(target _ _ _ _ _ _ _ hm)|exact(IHkeys rest ht)].
Qed.
Theorem checked:forall ops env p params ctors rd ms,checkBlockClasses ops env p params ctors=ret(rd,ms)->
  Forall(Params(InductiveBlocks.bs_nP p))ms.
Proof.
  intros ops env p params ctors rd ms hr;unfold checkBlockClasses in hr;
    apply bind_ok in hr as[rd'[hread hr]];apply bind_ok in hr as[keys[hk hr]];apply bind_ok in hr as[majors'[hm hr]];
    apply bind_ok in hr as[[][hg hr]];inversion hr;subst;exact(majors _ _ _ _ _ _ _ hm).
Qed.
Theorem normals:forall ops env p tys table ms out np,
  Forall(Params np)ms->classesNfs ops env p tys table ms=ret out->Forall(Params np)out.
Proof.
  intros ops env p tys table ms;induction ms;intros out np hp hr;cbn[classesNfs]in hr.
  - inversion hr;constructor.
  - inversion hp as[|? ? hm ht];subst;apply bind_ok in hr as[es[he hr]];apply bind_ok in hr as[rest[hrest hr]];
      inversion hr;subst;constructor;[exact hm|exact(IHms rest np ht hrest)].
Qed.
Definition Pins rp rule:=forall levels pins,rr_fire rule=FireNested levels pins->
  Forall(fun pin=>hasFvar pin=false /\ bvarBound pin<=rp)pins.
Theorem stored:forall find cv rp m rhss np,Params np m->np<=rp->
  Forall(Pins rp)(tgtStoredRules find cv rp m rhss).
Proof.
  intros find cv rp m rhss np hp hnp;apply Forall_forall;intros rule hi ls pins hfire.
  unfold tgtStoredRules in hi;destruct(majorMember m)as[q|]eqn:hm.
  - apply In_nth_error in hi as[j hj];destruct(StoredRuleSelection.sum_at _ _ _ _ _ _ hj)
      as[cv'[nf[rhs[_[_[_[_[_[_ hf]]]]]]]]];rewrite hf in hfire;discriminate.
  - apply in_map_iff in hi as[r[he hin]];subst rule;cbn[rr_fire]in hfire;unfold auxRuleFire in hfire;
      inversion hfire;subst pins;apply Forall_map;apply Forall_forall;intros e he.
    destruct(proj1(Forall_forall _ _)(hp hm)e he)as[hb hf].
    pose proof(prefix_closed rp 0 e ltac:(lia)ltac:(lia))as[hf' hb'];exact(conj hf' hb').
Qed.
Theorem accepted:forall ops env1 env2 envR p params ctors rd initial ms tys table g gens out,
  checkBlockClasses ops env1 p params ctors=ret(rd,initial)->
  classesNfs ops env2 p tys table initial=ret ms->genClasses g=ms->genNumParams g=InductiveBlocks.bs_nP p->
  classRecTysOk ops env2 g(InductiveBlocks.blockK p)(InductiveBlocks.bs_recs p)
    (map InductiveBlocks.rs_cvR(InductiveBlocks.bs_recs p))(readClasses rd)=ret gens->
  classRecsRulesOk ops env2 envR g(classRecOf(readClasses rd)gens)gens(readClasses rd)=ret out->
  forall i cv major rhss,nth_error out i=Some(cv,(major,rhss))->
  Forall(Pins(InductiveBlocks.rulePrefixAt p i))
    (tgtStoredRules(Env_find env2)cv(InductiveBlocks.rulePrefixAt p i)major rhss).
Proof.
  intros ops env1 env2 envR p params ctors rd initial ms tys table g gens out hc hn hg hnp ht hr i cv major rhss hout.
  destruct(RecursorBatchFacts.rules_indexed _ _ _ _ _ _ _ _ hr i cv major rhss hout)as[c[hcv[hcl[hm hrr]]]].
  destruct(RecursorBatchFacts.types_indexed _ _ _ _ _ _ _ _ ht i cv hcv)as[rc[incoming[c'[hrc[hinc[hcl' hty]]]]]].
  assert(c'=c)by congruence;subst c'.
  destruct(BlockRecursorFacts.classRecTyOk_generated _ _ _ _ _ _ _ _ hty)as[_[hrp rest]].
  apply stored with(np:=InductiveBlocks.bs_nP p).
  - rewrite hm,hg.
    pose proof(normals _ _ _ _ _ _ _ _(checked _ _ _ _ _ _ _ hc)hn)as hall.
    destruct(Nat.lt_ge_cases c(length ms)).
    + exact(proj1(Forall_forall _ _)hall _ (nth_In ms defaultMajor H)).
    + rewrite nth_overflow by assumption;intro he;cbn[majorArgs];constructor.
  - unfold InductiveBlocks.rulePrefixAt;rewrite(nth_error_nth _ _ InductiveBlocks.defaultRec hrc),hrp,hnp;lia.
Qed.
End StoredNestedPins.
Print Assumptions StoredNestedPins.accepted.
