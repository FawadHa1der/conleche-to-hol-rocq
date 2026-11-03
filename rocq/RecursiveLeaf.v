(** A checked direct recursive field lands in the actual indexed carrier.
    Index fitting is derived from the field's typed reading. This is the
    leaf used to prove that generated recursive calls satisfy LFP induction. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenTyping FlatPosDeriv FlatPosMono HoleMono HoleFrame
  ConstructorReturnTyping ConstructorTypeReading IndexedCtor TupleTower UnionRec.
Import ListNotations.
Unset Implicit Arguments.
Module RecursiveFieldLeaf.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivity FlatPositivityMono.
Theorem recursive_shape:forall ops env ctx prog dep kb e kind nf,
  FlatD ops env ctx prog dep kb e kind nf->forall t,kind=Recursive t->
  kb=0 /\ exists i ty h,getAppFn nf=EFVar i ty /\ nestHoleAt ctx prog i=Some h /\
    t=i-ctxNumParams ctx /\ i<hiAt ctx 0 /\
    length(getAppArgs nf)+length(keyArgs(holeKey h))=nestArity ctx(keyName(holeKey h)).
Proof.
  intros ops env ctx prog dep kb e kind nf hd;induction hd;intros t he.
  - discriminate.
  - destruct(IHhd t he)as[hk rest];discriminate.
  - destruct(kb =? 0)eqn:hk;[apply Nat.eqb_eq in hk|discriminate];inversion he;subst t.
    split;[exact hk|exists i,ty,h;repeat split;assumption].
Qed.
Theorem recursive_guard:forall ops env ctx prog dep kb e kind nf,
  FlatD ops env ctx prog dep kb e kind nf->forall t,kind=Recursive t->
  forallb(fun a=>negb(nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))a))(getAppArgs nf)=true.
Proof.
  intros ops env ctx prog dep kb e kind nf hd;induction hd;intros t he.
  - discriminate.
  - destruct(recursive_shape ops env ctx prog(S dep)(S kb)_ _ _ hd t he)as[hk _];discriminate.
  - assumption.
Qed.
Theorem recursive_root:forall ops env ctx dep e t nf(ids:nat->list Expr),
  FlatD ops env ctx [] dep 0 e(Recursive t)nf->
  (forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m))->
  t<length(ctxNames ctx) /\ exists ty,getAppFn nf=EFVar(ctxNumParams ctx+t)ty /\
    length(getAppArgs nf)=length(ids t).
Proof.
  intros ops env ctx dep e t nf ids hd harity.
  destruct(recursive_shape ops env ctx [] dep 0 e(Recursive t)nf hd t eq_refl)
    as[_[i[ty[h[hh[hl[ht[hi har]]]]]]]].
  unfold nestHoleAt in hl;destruct(ctxNumParams ctx <=? i)eqn:hp;[apply Nat.leb_le in hp|discriminate].
  rewrite app_nil_r in hl;unfold rootHoles in hl;rewrite nth_error_map in hl.
  destruct(nth_error(ctxNames ctx)(i-ctxNumParams ctx))as[name|]eqn:hn;[|discriminate].
  inversion hl;subst h;subst t;split.
  - apply nth_error_Some;rewrite hn;discriminate.
  - exists ty;split;[replace(ctxNumParams ctx+(i-ctxNumParams ctx))with i by lia;exact hh|].
    specialize(harity _ _ hn);simpl in har;lia.
Qed.
Section Member.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Local Notation "x ∈ y":=(P.mem C x y)(at level 50).
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem member_target:forall w np k n u ids params x m nf ty xs v,
  Tuples.InTupleSpace C M w k(MemberHoleFrames.indices C M H cval env phi u ids params)x->
  m<k->length xs=n->getAppFn nf=EFVar(np+m)ty->length(getAppArgs nf)=length(ids m)->
  TypeAt cval env phi(HoleMonotonicity.consList xs(MemberHoleFrames.frame C M H cval env phi k u ids params x))(np+k+n)nf->
  v ∈ interp cval env phi(HoleMonotonicity.consList xs(MemberHoleFrames.frame C M H cval env phi k u ids params x))(readAt(np+k+n)nf)->
  let idx:=IndexedConstructors.indexValue C M H cval env phi(u m)
    (HoleMonotonicity.consList xs(MemberHoleFrames.frame C M H cval env phi k u ids params x))(map(readAt(np+k+n))(getAppArgs nf))in
  idx ∈ MemberHoleFrames.indices C M H cval env phi u ids params m /\ v ∈ P.app C M(x m)idx.
Proof.
  intros w np k n u ids params x m nf ty xs v hx hm hn hh har ht hv.
  pose proof(ConstructorReturnTyping.member_return_fit C M H cval env phi w np k n u ids params x m nf ty xs hx hm hn hh har ht)as hfit.
  pose proof(ConstructorTypeReading.member_return_read C M H cval env phi np k n u ids params x m nf ty xs hm hn hh hfit)as hr.
  unfold ST in hv;rewrite hr in hv;split;[apply(MemberHoleFrames.indices_fit C M H cval env phi u ids params m);exact hfit|exact hv].
Qed.
Theorem member_major:forall w np k n u ids params x m nf ty xs v,
  Tuples.InTupleSpace C M w k(MemberHoleFrames.indices C M H cval env phi u ids params)x->
  m<k->length xs=n->getAppFn nf=EFVar(np+m)ty->length(getAppArgs nf)=length(ids m)->
  TypeAt cval env phi(HoleMonotonicity.consList xs(MemberHoleFrames.frame C M H cval env phi k u ids params x))(np+k+n)nf->
  v ∈ interp cval env phi(HoleMonotonicity.consList xs(MemberHoleFrames.frame C M H cval env phi k u ids params x))(readAt(np+k+n)nf)->
  UnionRecursion.tagged C M m
    (IndexedConstructors.indexValue C M H cval env phi(u m)
      (HoleMonotonicity.consList xs(MemberHoleFrames.frame C M H cval env phi k u ids params x))(map(readAt(np+k+n))(getAppArgs nf)))v ∈
  UnionRecursion.unionSet C M k(MemberHoleFrames.indices C M H cval env phi u ids params)x.
Proof.
  intros w np k n u ids params x m nf ty xs v hx hm hn hh har ht hv;
    destruct(member_target w np k n u ids params x m nf ty xs v hx hm hn hh har ht hv)as[hi hmem];
    apply(UnionRecursion.tagged_mem C M H);assumption.
Qed.
End Member.
End RecursiveFieldLeaf.
Print Assumptions RecursiveFieldLeaf.member_major.
