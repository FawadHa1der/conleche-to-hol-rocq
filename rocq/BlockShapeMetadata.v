(** The exact raw block recognizer enforces one declaration-level
    parameter list for all formers and constructors. Grouping/filtering
    constructors does not weaken that guard, including mutual blocks. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts.
Import ListNotations.
Unset Implicit Arguments.
Module BlockShapeMetadata.
Import InductiveBlocks.
Definition members ts ns groups:=map(fun a=>mkMemberShape(fst(fst a))(snd(fst a))(snd a))(combine(combine ts ns)groups).
Lemma member_formers:forall ts ns groups,length ns=length ts->length groups=length ts->
  map ms_cvT(members ts ns groups)=ts.
Proof.
  induction ts;intros[|n ns][|g groups]hn hg;cbn[length]in hn,hg;try discriminate;try reflexivity.
  cbn[members combine map ms_cvT];f_equal;apply IHts;lia.
Qed.
Lemma member_groups:forall ts ns groups ms,In ms(members ts ns groups)->In(ms_ctors ms)groups.
Proof.
  induction ts;intros[|n ns][|g groups]ms hm;cbn[members combine map]in hm;try contradiction.
  destruct hm as[<-|hm];[left;reflexivity|right;apply(IHts ns groups ms hm)].
Qed.
Lemma group_subset:forall names lps np k cs group,In group(blockGroups names lps np k cs)->forall ca,In ca group->In ca cs.
Proof.
  intros names lps np k cs group hg ca hc;unfold blockGroups in hg;destruct(k =? 1).
  - destruct hg as[<-|hg];[exact hc|contradiction].
  - apply in_map_iff in hg as[m[<- hm]];apply filter_In in hc;exact(proj1 hc).
Qed.
Theorem shape:forall np decl p,blockShape np decl=Some p->
  (forall ms,In ms(bs_members p)->cv_lparams(ms_cvT ms)=blockLps p) /\
  (forall cv nf,In(cv,nf)(allCtors p)->cv_lparams cv=blockLps p).
Proof.
  intros np decl p hr;unfold blockShape in hr.
  destruct(blockSplit decl)as[[ts[cs rs]]|]eqn:hs;try discriminate.
  destruct ts as[|cv0 ts];try discriminate;destruct rs as[|[cvR rec]rs];try discriminate.
  cbn beta iota zeta in hr.
  match type of hr with context[blockMemberCounts ?a ?b ?c ?d ?e ?f ?g]=>
    destruct(blockMemberCounts a b c d e f g)as[ns|]eqn:hn end;try discriminate.
  match type of hr with context[if ?guard then _ else _]=>destruct guard eqn:hguards end;try discriminate.
  inversion hr;subst p;clear hr.
  repeat rewrite andb_true_iff in hguards;destruct hguards as[[[ha hb]hformers]hctors].
  pose proof(blockMemberCounts_length _ _ _ _ _ _ _ _ hn)as hns.
  set(groups:=blockGroups(map cv_name(cv0::ts))(cv_lparams cv0)np(length(cv0::ts))(map(fun c=>(fst c,snd(snd c)))cs)).
  assert(hgs:length groups=length(cv0::ts))by(apply blockGroups_length).
  assert(hform:map ms_cvT(members(cv0::ts)ns groups)=cv0::ts)by(apply member_formers;assumption).
  assert(hlps:match members(cv0::ts)ns groups with []=>[]|m::_=>cv_lparams(ms_cvT m)end=cv_lparams cv0).
  { destruct(members(cv0::ts)ns groups)as[|m rest];cbn[map]in hform;inversion hform;reflexivity. }
  change((forall ms,In ms(members(cv0::ts)ns groups)->cv_lparams(ms_cvT ms)=
    match members(cv0::ts)ns groups with []=>[]|m::_=>cv_lparams(ms_cvT m)end) /\
    (forall cv nf,In(cv,nf)(concat(map ms_ctors(members(cv0::ts)ns groups)))->cv_lparams cv=
    match members(cv0::ts)ns groups with []=>[]|m::_=>cv_lparams(ms_cvT m)end)).
  rewrite hlps;split.
  - intros ms hm;apply list_Name_eqb_eq;apply(proj1(forallb_forall _ _)hformers(ms_cvT ms)).
    rewrite <-hform;apply in_map;exact hm.
  - intros cv nf hc;apply in_concat in hc as[group[hgroup hc]];apply in_map_iff in hgroup as[ms[<- hms]].
    pose proof(group_subset _ _ _ _ _ (ms_ctors ms)(member_groups _ _ _ _ hms)(cv,nf)hc)as hca.
    apply in_map_iff in hca as[[c[np' nf']][he hin]];inversion he;subst c nf';cbn[fst snd]in *.
    pose proof(proj1(forallb_forall _ _)hctors _ hin)as hh;repeat rewrite andb_true_iff in hh.
    apply list_Name_eqb_eq;exact(proj2(proj1 hh)).
Qed.
Theorem parts:forall np decl parts,blockParts np decl=Some parts->
  (forall ms,In ms(bs_members(toBlockShape parts))->cv_lparams(ms_cvT ms)=blockLps(toBlockShape parts)) /\
  (forall cv nf,In(cv,nf)(allCtors(toBlockShape parts))->cv_lparams cv=blockLps(toBlockShape parts)).
Proof.
  intros np decl parts hr;unfold blockParts in hr;destruct(blockShape np decl)as[p|]eqn:hp;try discriminate;inversion hr;subst;exact(shape _ _ _ hp).
Qed.
End BlockShapeMetadata.
Print Assumptions BlockShapeMetadata.parts.
