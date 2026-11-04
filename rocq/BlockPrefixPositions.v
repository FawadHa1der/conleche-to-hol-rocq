(** Computational member-to-class and prefix-position maps. The class
    coverage guard proves that these actual lookups select the motive and
    minor positions used by source generation, including permuted classes. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  ClassMajorFacts ClassOwnMetadata ClassReadBounds ClassFieldBounds MotiveSlotFacts.
Import ListNotations.
Unset Implicit Arguments.
Module BlockPrefixPositions.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Fixpoint classOf(ms:list TargetMajor)(member:nat):option nat:=match ms with
  |[]=>None
  |m::rest=>if InductiveBlocks.optionNatEq(majorMember m)(Some member)then Some 0 else option_map S(classOf rest member)
  end.
Lemma classOf_sound:forall ms member c,classOf ms member=Some c->
  exists m,nth_error ms c=Some m /\ majorMember m=Some member.
Proof.
  induction ms;intros member c hc;cbn[classOf]in hc;[discriminate|].
  destruct(InductiveBlocks.optionNatEq(majorMember a)(Some member))eqn:ha.
  - inversion hc;subst;exists a;split;[reflexivity|apply ClassMajorFacts.optionNatEq_some;exact ha].
  - destruct(classOf ms member)as[q|]eqn:hq;try discriminate;inversion hc;subst.
    destruct(IHms member q hq)as[m[hm ht]];exists m;auto.
Qed.
Lemma classOf_exists:forall ms i m,nth_error ms i=Some m->forall t,majorMember m=Some t->exists c,classOf ms t=Some c.
Proof.
  induction ms;intros[|i]m hm t ht;try discriminate;cbn[classOf].
  - inversion hm;subst;rewrite ht;cbn[InductiveBlocks.optionNatEq];rewrite Nat.eqb_refl;exists 0;reflexivity.
  - destruct(InductiveBlocks.optionNatEq(majorMember a)(Some t));[exists 0;reflexivity|].
    destruct(IHms i m hm t ht)as[c hc];rewrite hc;exists(S c);reflexivity.
Qed.
Theorem classOf_unique:forall k ms,ClassMajorFacts.Coverage k ms->forall t c m,t<k->nth_error ms c=Some m->majorMember m=Some t->classOf ms t=Some c.
Proof.
  intros k ms hc t c m ht hm hmt;destruct(classOf_exists ms c m hm t hmt)as[q hq].
  destruct(classOf_sound ms t q hq)as[m'[hm' hmt']].
  rewrite(ClassMajorFacts.coverage_injective k ms hc t q c m' m ht hm' hm hmt' hmt)in hq;exact hq.
Qed.
Theorem classOf_nth:forall k ms,ClassMajorFacts.Coverage k ms->forall t c,t<k->
  majorMember(nth c ms defaultMajor)=Some t->classOf ms t=Some c.
Proof.
  intros k ms hc t c ht hm;assert(hc':c<length ms).
  { destruct(Nat.lt_ge_cases c(length ms));[assumption|rewrite nth_overflow in hm by assumption;discriminate]. }
  exact(classOf_unique k ms hc t c _ ht(nth_error_nth' ms defaultMajor hc')hm).
Qed.
Definition motivePos g member:=genNumParams g+
  match classOf(genClasses g)member with
  |Some c=>match motiveSlot(mkClassRead(genSlots g)[])c with Some pos=>pos|None=>0 end
  |None=>0 end.
Definition minorPos g ctors member j:=genNumParams g+
  match classOf(genClasses g)member with
  |Some c=>match classMinorSlot(mkClassRead(genSlots g)[])c(cv_name(fst(nth j(nth member ctors[]) (InductiveBlocks.defaultCV,0))))with
    |inr(pos,_)=>pos|inl _=>0 end
  |None=>0 end.
Theorem motive_position:forall k g rd ms member c pos,
  genClasses g=ms->genSlots g=readSlots rd->ClassMajorFacts.Coverage k ms->member<k->
  majorMember(nth c ms defaultMajor)=Some member->motiveSlot rd c=Some pos->motivePos g member=genNumParams g+pos.
Proof.
  intros k g rd ms member c pos hg hs hc hm hown hp;unfold motivePos;rewrite hg,(classOf_nth k ms hc member c hm hown),hs.
  change(motiveSlot(mkClassRead(readSlots rd)[])c=Some pos)in hp;rewrite hp;reflexivity.
Qed.
Theorem minor_position:forall k g rd ms ctors member c pos cv nf j cs ihs,
  genClasses g=ms->genSlots g=readSlots rd->ClassMajorFacts.Coverage k ms->member<k->
  majorMember(nth c ms defaultMajor)=Some member->nth_error ctors member=Some cs->nth_error cs j=Some(cv,nf)->
  classMinorSlot rd c(cv_name cv)=ret(pos,ihs)->minorPos g ctors member j=genNumParams g+pos.
Proof.
  intros k g rd ms ctors member c pos cv nf j cs ihs hg hs hc hm hown hcs hj hp.
  unfold minorPos;rewrite hg,(classOf_nth k ms hc member c hm hown),hs,(nth_error_nth _ _ []hcs),(nth_error_nth _ _ (InductiveBlocks.defaultCV,0)hj);cbn[fst].
  change(classMinorSlot(mkClassRead(readSlots rd)[])c(cv_name cv)=ret(pos,ihs))in hp;rewrite hp;reflexivity.
Qed.
Lemma coverage_member_map:forall k ms ns,map majorMember ms=map majorMember ns->
  ClassMajorFacts.Coverage k ms=ClassMajorFacts.Coverage k ns.
Proof.
  intros k ms ns he.
  assert(hcount:forall t,length(filter(fun m=>InductiveBlocks.optionNatEq(majorMember m)(Some t))ms)=
    length(filter(fun m=>InductiveBlocks.optionNatEq(majorMember m)(Some t))ns)).
  { revert ns he;induction ms;intros[|n ns]he t;try discriminate;[reflexivity|].
    inversion he as[[hh ht]];cbn[filter];rewrite hh;destruct(InductiveBlocks.optionNatEq(majorMember n)(Some t));
      cbn[length];rewrite(IHms ns ht t);reflexivity. }
  assert(hbool:forall xs,
    forallb(fun t=>length(filter(fun m=>InductiveBlocks.optionNatEq(majorMember m)(Some t))ms)=?1)xs=
    forallb(fun t=>length(filter(fun m=>InductiveBlocks.optionNatEq(majorMember m)(Some t))ns)=?1)xs).
  { induction xs;[reflexivity|cbn[forallb];rewrite hcount,IHxs;reflexivity]. }
  unfold ClassMajorFacts.Coverage;rewrite hbool;reflexivity.
Qed.
Theorem checked_coverage:forall ops env p params ctors rd majors tys table ms,
  checkBlockClasses ops env p params ctors=ret(rd,majors)->classesNfs ops env p tys table majors=ret ms->
  ClassMajorFacts.Coverage(InductiveBlocks.blockK p)ms.
Proof.
  intros ops env p params ctors rd majors tys table ms hc hn.
  rewrite(coverage_member_map _ ms majors(ClassMajorFacts.classesNfs_memberMap _ _ _ _ _ _ _ hn)).
  exact(ClassMajorFacts.checked_coverage _ _ _ _ _ _ _ hc).
Qed.
End BlockPrefixPositions.
Print Assumptions BlockPrefixPositions.motive_position.
Print Assumptions BlockPrefixPositions.minor_position.
