(** The ground-hoist name index is built in stream order and retains the
    first declaration of a duplicated name, as the source hash-map loop. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceUsedConstants.
Import ListNotations.
Unset Implicit Arguments.
Module SourceHoistIndex.
Definition Index:=list(Name*nat).
Fixpoint get(idx:Index)n:=match idx with
  | []=>None|(key,i)::rest=>if Name_eqb key n then Some i else get rest n end.
Definition addFirst idx n i:=match get idx n with Some _=>idx|None=>(n,i)::idx end.
Fixpoint names i ns idx:=match ns with[]=>idx|n::rest=>names i rest(addFirst idx n i)end.
Fixpoint buildFrom i ds idx:=match ds with[]=>idx|d::rest=>buildFrom(S i)rest(names i(decl_names d)idx)end.
Definition build ds:=buildFrom 0 ds[].
Definition Bounded size idx:=forall n i,get idx n=Some i ->i<size.
Lemma add_bound : forall size idx n i,Bounded size idx ->i<size ->Bounded size(addFirst idx n i).
Proof.
  intros size idx n i hb hi;unfold addFirst;destruct(get idx n);[exact hb|].
  intros key j hj;cbn[get]in hj;destruct(Name_eqb n key);[inversion hj;subst j;exact hi|exact(hb key j hj)].
Qed.
Lemma names_bound : forall ns size idx i,Bounded size idx ->i<size ->Bounded size(names i ns idx).
Proof. induction ns;intros;cbn[names];[assumption|apply IHns;[apply add_bound;assumption|assumption]]. Qed.
Lemma build_bound : forall ds size idx i,Bounded size idx ->i+length ds<=size ->Bounded size(buildFrom i ds idx).
Proof.
  induction ds as[|d ds ih];intros size idx i hb hi;cbn[buildFrom];[exact hb|].
  apply ih;[apply names_bound;[exact hb|cbn[length]in hi;lia]|cbn[length]in hi;lia].
Qed.
Theorem bounded : forall ds,Bounded(length ds)(build ds).
Proof. intro ds;apply build_bound;[intros n i h;discriminate|lia]. Qed.
Lemma add_keeps : forall idx n i key old,get idx key=Some old ->get(addFirst idx n i)key=Some old.
Proof.
  intros idx n i key old ho;unfold addFirst;destruct(get idx n)eqn:hn;[exact ho|].
  cbn[get];destruct(Name_eqb n key)eqn:he;[apply Name_eqb_eq in he;subst n;rewrite ho in hn;discriminate|exact ho].
Qed.
Lemma names_keep : forall ns idx i key old,get idx key=Some old ->get(names i ns idx)key=Some old.
Proof. induction ns;intros;cbn[names];[assumption|apply IHns;apply add_keeps;assumption]. Qed.
Theorem build_keeps : forall ds idx i key old,get idx key=Some old ->get(buildFrom i ds idx)key=Some old.
Proof. induction ds;intros;cbn[buildFrom];[assumption|apply IHds;apply names_keep;assumption]. Qed.
Fixpoint referenced idx(ns:list Name):list nat:=match ns with
  | []=>[]|n::rest=>match get idx n with Some j=>j::referenced idx rest|None=>referenced idx rest end end.
Definition edges ds i k:=filter(fun j=>(i <? j)&&negb(j=?k))
  (referenced(build ds)(SourceUsedConstants.used(nth k ds(DeclBasis BasisFalse)))).
Theorem referenced_bound : forall ns idx size,Bounded size idx ->Forall(fun n=>n<size)(referenced idx ns).
Proof.
  induction ns;intros idx size hb;cbn[referenced];[constructor|].
  destruct(get idx a)eqn:hg;[constructor;[exact(hb a n hg)|apply IHns;exact hb]|apply IHns;exact hb].
Qed.
Lemma filter_forall : forall A(P:A->Prop)f xs,Forall P xs ->Forall P(filter f xs).
Proof. intros A P f xs h;induction h;cbn[filter];[constructor|destruct(f x);auto]. Qed.
Theorem edges_bound : forall ds i k,Forall(fun n=>n<length ds)(edges ds i k).
Proof. intros;apply filter_forall,referenced_bound,bounded. Qed.
Definition degree ds i:=fold_right Nat.max 0(map(fun k=>length(edges ds i k))(seq 0(length ds))).
Lemma max_member : forall xs n,In n xs ->n<=fold_right Nat.max 0 xs.
Proof. induction xs;intros n h;[contradiction|destruct h as[<-|h];cbn[fold_right];[lia|specialize(IHxs n h);lia]]. Qed.
Theorem edges_length : forall ds i k,k<length ds ->length(edges ds i k)<=degree ds i.
Proof.
  intros ds i k hk;unfold degree;apply max_member;apply in_map_iff;exists k;split;[reflexivity|apply in_seq;lia].
Qed.
End SourceHoistIndex.
Print Assumptions SourceHoistIndex.edges_bound.
