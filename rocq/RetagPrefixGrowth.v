(** A fresh model extension may change only the metadata of its new
    declarations while retaining their names and their exact values. Old
    records are left intact. This constructs actual EnvironmentGrowth,
    rather than inferring operational preservation from equal signatures. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Semantics EnvExtend EnvironmentGrowth.
Import ListNotations.
Unset Implicit Arguments.
Module RetagPrefixGrowth.
Lemma absent:forall xs ys,map ci_name xs=map ci_name ys->forall n,
  find_const xs n=None->find_const ys n=None.
Proof.
  induction xs as[|x xs ih];intros[|y ys]he n hn;cbn[map]in he;try discriminate;[reflexivity|].
  injection he as hh ht;cbn[find_const]in hn|-*;rewrite <-hh.
  destruct(Name_eqb(ci_name x)n);[discriminate|exact(ih ys ht n hn)].
Qed.
Section Growth.
Context{V:Type}{ST:SetTheory V}.
Lemma length_monotone:forall env (cval:Name->(Name->nat)->V) next (nextval:Name->(Name->nat)->V),
  EnvironmentGrowth.Grows env cval next nextval->length(env_consts env)<=length(env_consts next).
Proof. intros env cval next nextval hg;induction hg;cbn[env_consts length];lia. Qed.
Theorem prefix:forall env (cval:Name->(Name->nat)->V) next (nextval:Name->(Name->nat)->V),
  EnvironmentGrowth.Grows env cval next nextval->forall xs ys,
  env_consts next=xs++env_consts env->env_tables next=env_tables env->
  map ci_name xs=map ci_name ys->
  EnvironmentGrowth.Grows env cval(mkEnv(ys++env_consts env)(env_tables env))nextval.
Proof.
  intros env cval next nextval hg;induction hg;intros xs ys hc ht hn.
  - assert(hlen:length xs=0).
    { pose proof(f_equal(@length ConstantInfo)hc)as hsize;rewrite length_app in hsize;lia. }
    apply length_zero_iff_nil in hlen;subst xs;destruct ys;[|discriminate].
    cbn[List.app];destruct env;apply EnvironmentGrowth.grows_refl.
  - assert(hlen:length(env_consts env0)<=length(env_consts env))by(exact(length_monotone _ _ _ _ hg)).
    destruct xs as[|x xs].
    { cbn[List.app env_consts]in hc;pose proof(f_equal(@length ConstantInfo)hc)as hsize;cbn[length List.app]in hsize;lia. }
    destruct ys as[|y ys];[discriminate|].
    cbn[map]in hn;injection hn as hname hnames.
    cbn[env_consts List.app]in hc;injection hc as hhead htail;subst x.
    pose proof(IHhg xs ys htail ht hnames)as hprev.
    cbn[List.app];rewrite hname.
    apply(@EnvironmentGrowth.grows_step V env0 cval0 (mkEnv(ys++env_consts env0)(env_tables env0))cval y value);[exact hprev|].
    unfold Env_find;cbn[env_consts];apply(absent(env_consts env)(ys++env_consts env0)).
    + rewrite htail,!map_app,hnames;reflexivity.
    + rewrite <-hname;exact H.
Qed.
End Growth.
End RetagPrefixGrowth.
Print Assumptions RetagPrefixGrowth.prefix.
