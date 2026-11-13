(** A raw constructor returned by the actual container lookup retains
    its exact constructor constant, including the stored field count. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity ClassFieldBounds.
Import ListNotations.
Unset Implicit Arguments.
Module ContainerCtorLookup.
Import BlockInstallation BlockPositivity.
Lemma found_name:forall env name ci,Env_find env name=Some ci->ci_name ci=name.
Proof.
  intros env name ci;unfold Env_find;induction(env_consts env)as[|head rest ih];intro found;cbn[find_const]in found;[discriminate|].
  destruct(Name_eqb(ci_name head)name)eqn:equal.
  - inversion found;subst;apply Name_eqb_eq;exact equal.
  - exact(ih found).
Qed.
Lemma entry:forall name ci cv np nf,nestCtorEntry name ci=Some(cv,(np,nf))->ci=CICtor cv np nf.
Proof.
  intros name ci cv np nf run;destruct ci;try discriminate;unfold nestCtorEntry in run.
  destruct(InductiveBlocks.stripPis _ _)as[[ds body]|];try discriminate;destruct(getAppFn body);try discriminate.
  destruct(Name_eqb _ _);try discriminate;inversion run;reflexivity.
Qed.
Theorem checked:forall env ctx,(forall name,ctxFind ctx name=Env_find env name)->forall name np cs,
  nestContainer ctx name=Some(np,cs)->forall cv nf,In(cv,nf)cs->exists cp,Env_find env(cv_name cv)=Some(CICtor cv cp nf).
Proof.
  intros env ctx same name np cs run cv nf inside;unfold nestContainer in run;rewrite same in run.
  destruct(Env_find env name)as[ci|];try discriminate;destruct ci;try discriminate.
  remember(filterMap _ _)as entries eqn:entriesEq.
  assert(mapped:cs=map(fun ca:ConstantVal*(nat*nat)=>(fst ca,snd(snd ca)))entries).
  { destruct entries as[|[first[np' nf']]entries];inversion run;reflexivity. }
  rewrite mapped in inside;apply in_map_iff in inside as[[cv'[cp nf']][equal member]].
  cbn[fst snd]in equal;inversion equal;subst cv' nf'.
  rewrite entriesEq in member;apply ClassFieldBounds.filterMap_In in member as[n[named actual]].
  rewrite same in actual;destruct(Env_find env n)as[ctor|]eqn:lookup;try discriminate.
  cbn[optionBind]in actual;pose proof(entry name ctor cv cp nf actual)as ctorEq;subst ctor.
  pose proof(found_name env n(CICtor cv cp nf)lookup)as sameName;change(cv_name cv=n)in sameName.
  exists cp;rewrite sameName;exact lookup.
Qed.
Theorem functional:forall env cs,
  (forall cv nf,In(cv,nf)cs->exists cp,Env_find env(cv_name cv)=Some(CICtor cv cp nf))->
  forall ca cb,In ca cs->In cb cs->cv_name(fst ca)=cv_name(fst cb)->ca=cb.
Proof.
  intros env cs lookups[cv nf][cv' nf']first second equal;cbn[fst]in equal.
  destruct(lookups cv nf first)as[cp found];destruct(lookups cv' nf' second)as[cp' found'];rewrite equal,found' in found;inversion found;reflexivity.
Qed.
End ContainerCtorLookup.
Print Assumptions ContainerCtorLookup.checked.
