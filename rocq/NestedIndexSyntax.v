(** ContN2's syntactic premise comes from the real nestInstType guards,
    including its fueled universe comparison. No index-domain property
    is inferred merely from the value of a former. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity LevelCompare.
Import ListNotations.
Unset Implicit Arguments.
Module NestedIndexSyntax.
Import BlockInstallation BlockPositivity.
Module B:=InductiveBlocks.
Local Opaque UniverseCompare.isEquiv UniverseCompare.leq.
Fixpoint PiFree names lo hi e:Prop:=match e with
  |EForall a b=>nestOcc names lo hi a=false /\PiFree names lo hi b
  |ESort _=>True|_=>False end.
Theorem binders:forall e names lo hi s,snd(B.piBinders e)=ESort s->
  existsb(nestOcc names lo hi)(fst(B.piBinders e))=false->PiFree names lo hi e.
Proof.
  induction e;intros names lo hi s tail free;try discriminate;try exact I.
  cbn[B.piBinders]in tail,free;destruct(B.piBinders e2)as[bs body]eqn:parts;cbn in tail,free;apply orb_false_iff in free as[head rest].
  split;[exact head|apply(IHe2 names lo hi s);cbn;assumption].
Qed.
Theorem checked:forall ctx hi key ni ty,nestInstType ctx hi key=ret(ni,ty)->
  exists cv caps s,ctxFind ctx(keyName key)=Some(CIInd cv caps) /\
    length(keyLevels key)=length(cv_lparams cv) /\
    isSome(B.stripPis(length(keyArgs key))(cv_type cv))=true /\
    instPisWith(keyArgs key)(instantiateLevels(cv_lparams cv)(keyLevels key)(cv_type cv))=Some ty /\
    snd(B.piBinders ty)=ESort s /\ni=length(fst(B.piBinders ty)) /\
    PiFree(ctxNames ctx)(ctxNumParams ctx)hi ty /\
    forall phi,Level_eval phi s=Level_eval phi(ctxSort ctx).
Proof.
  intros ctx hi key ni ty run;unfold nestInstType in run.
  apply bind_ok in run as[cv[hcv run]];apply unwrap_ok in hcv.
  destruct(ctxFind ctx(keyName key))as[info|]eqn:lookup;[destruct info|];try discriminate;inversion hcv;subst cv.
  apply bind_ok in run as[[][arity run]];apply guard_ok in arity as[arity _];apply Nat.eqb_eq in arity.
  apply bind_ok in run as[[][strip run]];apply guard_ok in strip as[strip _].
  apply bind_ok in run as[tail[body run]];apply unwrap_ok in body.
  apply bind_ok in run as[s[sort run]];apply unwrap_ok in sort.
  destruct(snd(B.piBinders tail))eqn:endSort;try discriminate;inversion sort;subst s.
  apply bind_ok in run as[[][free run]];apply guard_ok in free as[free _];apply negb_true_iff in free.
  apply bind_ok in run as[ok[compare run]];unfold liftFueled in compare;apply unwrap_ok in compare.
  apply bind_ok in run as[[][accepted run]];apply guard_ok in accepted as[accepted _];subst ok.
  inversion run;subst ni ty.
  exists val,caps,l;do 6(split;[assumption||reflexivity|]);split.
  - eapply binders;[exact endSort|exact free].
  - exact(UniverseCompare.isEquiv_sound _ _ compare).
Qed.
End NestedIndexSyntax.
Print Assumptions NestedIndexSyntax.checked.
