(** Constructor syntax retrieved through a nested container has the scopes
    of the actual stored declaration. Filtering and group concatenation
    preserve these facts, including partially populated container records. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity SourceScopes.
Import ListNotations.
Unset Implicit Arguments.
Module NestStoredConstructors.
Import BlockInstallation BlockPositivity.
Definition Closed cv:=hasFvar(cv_type cv)=false/\bvarBound(cv_type cv)=0.
Lemma entry:forall name ci cv np nf,nestCtorEntry name ci=Some(cv,(np,nf))->toConstantVal ci=cv.
Proof.
  intros name ci cv np nf hr;destruct ci;cbn[nestCtorEntry]in hr;try discriminate.
  destruct(InductiveBlocks.stripPis _ _)as[[ds body]|];try discriminate.
  destruct(getAppFn body);try discriminate;destruct(Name_eqb _ _);inversion hr;reflexivity.
Qed.
Section Lookup.
Variables(env:Env)(ctx:NestCtx).
Hypothesis scopes:SourceScopes.Scoped env.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Lemma raw_closed:forall name names,
  Forall(fun q=>Closed(fst q))(filterMap(fun n=>optionBind(ctxFind ctx n)(nestCtorEntry name))names).
Proof.
  intros name names;induction names as[|n names ih];cbn[filterMap];[constructor|].
  rewrite lookup;destruct(Env_find env n)as[ci|]eqn:hc;cbn[optionBind];[|exact ih].
  destruct(nestCtorEntry name ci)as[[cv[np nf]]|]eqn:he;[|exact ih];constructor;[|exact ih].
  pose proof(entry name ci cv np nf he)as hv.
  destruct(proj1(scopes n ci hc))as[hl[hf hb]];unfold Closed;rewrite <-hv;auto.
Qed.
Theorem container:forall name np cs,nestContainer ctx name=Some(np,cs)->Forall(fun q=>Closed(fst q))cs.
Proof.
  intros name np cs hr;unfold nestContainer in hr;rewrite lookup in hr.
  destruct(Env_find env name)as[ci|]eqn:hc;[destruct ci|];try discriminate.
  pose proof(raw_closed name(caps_ctors caps))as hs.
  destruct(filterMap _ _)as[|[cv[np' nf]]rest]eqn:hraw;inversion hr;subst;[constructor|].
  exact(proj2(Forall_map(fun c:InductiveBlocks.RawCtor=>(fst c,snd(snd c)))(fun q=>Closed(fst q))((cv,(np,nf))::rest))hs).
Qed.
Theorem group:forall names np cs,nestGroupCtors ctx np names=ret cs->Forall(fun q=>Closed(fst q))cs.
Proof.
  intro names;induction names as[|n names ih];intros np cs hr;cbn[nestGroupCtors]in hr;[inversion hr;constructor|].
  apply bind_ok in hr as[[np' ctors][hc hr]];apply unwrap_ok in hc.
  apply bind_ok in hr as[[][hg hr]];apply bind_ok in hr as[rest[ht hr]];inversion hr;subst.
  apply Forall_app;split;[exact(container n np' ctors hc)|exact(ih np rest ht)].
Qed.
End Lookup.
End NestStoredConstructors.
Print Assumptions NestStoredConstructors.group.
