(** The group produced by an accepted nested key is exactly the whole
    recorded mutual block. This connects executable group expansion to
    the group on which the stored LFP comparison is applied. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity StoredLfpDatum StoredContainerCoverage NestGroupFacts.
Import ListNotations.
Unset Implicit Arguments.
Module StoredContainerGroup.
Import BlockInstallation BlockPositivity.
Module D:=StoredLfpDatum.
Module Pn:=StoredContainerCoverage.
Record Facts{V}(ctx:NestCtx)(datum:D.Data V)(hi:nat)(us:list Level)(ds:list Expr)(grp:list(Name*Expr)):Prop:={
  nonempty:grp<>[];
  distinct:NoDup(map fst grp);
  complete:forall n,In n(map fst grp)<->In n(D.names datum);
  members:forall p,In p grp->exists m,m<D.members datum /\fst p=D.member datum m;
  instantiated:forall p,In p grp->exists ni,nestInstType ctx hi(mkNestKey(fst p)us ds)=ret(ni,snd p)
}.
Definition InGroup{V}(datum:D.Data V)(grp:list(Name*Expr))m:=m<D.members datum /\In(D.member datum m)(map fst grp).
Theorem all_members:forall V ctx(datum:D.Data V)hi us ds grp,
  length(D.names datum)=D.members datum->Facts ctx datum hi us ds grp->forall m,m<D.members datum->InGroup datum grp m.
Proof.
  intros V ctx datum hi us ds grp len facts m hm;split;[exact hm|].
  apply(complete ctx datum hi us ds grp facts);unfold D.member;apply nth_In;lia.
Qed.
Section Coverage.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variables(env:Env)(ctx:NestCtx)(cval:Name->(Name->nat)->V)(presentations:Pn.Presentations C M H cval).
Hypothesis cover:Pn.Cover env ctx(Pn.blocks C M H cval presentations).
Theorem expanded:forall n cv caps hi us ds ni cty grp,
  Env_find env n=Some(CIInd cv caps)->Name_mem n(ctxNames ctx)=false->n<>quotName->
  nestInstType ctx hi(mkNestKey n us ds)=ret(ni,cty)->
  nestGrowGroup ctx hi us ds(nestFrameMates ctx n)[(n,cty)]=ret grp->
  exists datum,In datum(Pn.blocks C M H cval presentations) /\Facts ctx datum hi us ds grp.
Proof.
  intros n cv caps hi us ds ni cty grp lookup outside notquot head run.
  destruct(Pn.external env ctx _ cover n cv caps lookup outside notquot)as[datum[recorded[m[hm name]]]].
  pose proof(Pn.names_length C M H cval presentations datum recorded)as len.
  pose proof(Pn.block_metadata env ctx _ cover datum recorded)as metadata.
  assert(headName:In n(D.names datum)).
  { rewrite <-name;unfold D.member;apply nth_In;lia. }
  assert(block:nestBlockOf ctx n=D.names datum).
  { unfold nestBlockOf;rewrite(Pn.find_matches env ctx _ cover n),lookup.
    apply(Pn.all_names env ctx datum metadata m hm cv caps);rewrite name;exact lookup. }
  destruct(NestGroupFacts.group ctx n hi us ds cty grp ni head run)as[hd[names[unique[all instances]]]].
  exists datum;split;[exact recorded|constructor].
  - intro nil;rewrite nil in hd;discriminate.
  - exact unique.
  - intro c;rewrite all,block;split;[intros[->|hc];assumption|intro hc;right;exact hc].
  - intros p hp.
    assert(hpname:In(fst p)(D.names datum)).
    { assert(hmap:In(fst p)(map fst grp))by(apply in_map;exact hp).
      apply all in hmap as[he|he];[rewrite he;exact headName|rewrite block in he;exact he]. }
    apply In_nth_error in hpname as[j hj];exists j;split.
    + rewrite <-len;apply nth_error_Some;rewrite hj;discriminate.
    + unfold D.member;symmetry;exact(nth_error_nth _ _ NAnon hj).
  - intros p hp;apply Forall_forall with(x:=p)in instances;assumption.
Qed.
End Coverage.
End StoredContainerGroup.
Print Assumptions StoredContainerGroup.expanded.
