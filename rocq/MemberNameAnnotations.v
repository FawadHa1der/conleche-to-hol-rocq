(** Canonical crest annotations contain only fresh variables at Sort 0.
    Combined with the actual uniform occurrence guard, this proves deep
    name absence, including annotations, before normalization. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity MemberNameSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module MemberNameAnnotations.
Import BlockInstallation BlockPositivity MemberNameSyntax.
Fixpoint annOcc names e:=match e with
 |EFVar _ ty=>occDeep names ty
 |EApp a b|ELam a b|EForall a b=>annOcc names a||annOcc names b
 |ELet a b c=>annOcc names a||annOcc names b||annOcc names c
 |EProj _ _ e=>annOcc names e
 |_=>false end.
Lemma from_closed:forall e names,hasFvar e=false->annOcc names e=false.
Proof.
  induction e;intros names he;cbn[hasFvar annOcc]in *;try reflexivity;try discriminate.
  - apply orb_false_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in he as[hab hc];apply orb_false_iff in hab as[ha hb];rewrite IHe1,IHe2,IHe3 by assumption;reflexivity.
  - apply IHe;assumption.
Qed.
Lemma combine:forall e names,nestOcc names 0 0 e=false->annOcc names e=false->occDeep names e=false.
Proof.
  induction e;intros names he ha;cbn[nestOcc annOcc occDeep]in *;try reflexivity;try exact he;try exact ha.
  - apply orb_false_iff in he as[h1 h2];apply orb_false_iff in ha as[a1 a2];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in he as[h1 h2];apply orb_false_iff in ha as[a1 a2];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in he as[h1 h2];apply orb_false_iff in ha as[a1 a2];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in he as[h12 h3];apply orb_false_iff in h12 as[h1 h2].
    apply orb_false_iff in ha as[a12 a3];apply orb_false_iff in a12 as[a1 a2];rewrite IHe1,IHe2,IHe3 by assumption;reflexivity.
  - apply IHe;assumption.
Qed.
Lemma instantiate:forall e names v k,annOcc names e=false->annOcc names v=false->annOcc names(instantiate1 e v k)=false.
Proof.
  induction e;intros names v k he hv;cbn[instantiate1 annOcc]in *;try reflexivity;try exact he.
  - destruct(n =? k);[exact hv|destruct(k <? n);reflexivity].
  - apply orb_false_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in he as[hab hc];apply orb_false_iff in hab as[ha hb];rewrite IHe1,IHe2,IHe3 by assumption;reflexivity.
  - apply IHe;assumption.
Qed.
Lemma inst_pis:forall args names e out,Forall(fun a=>annOcc names a=false)args->annOcc names e=false->
  instPisWith args e=Some out->annOcc names out=false.
Proof.
  induction args;intros names e out ha he run;[inversion run;subst;exact he|].
  destruct e;try discriminate;cbn[instPisWith]in run;inversion ha;subst.
  apply orb_false_iff in he as[hdom hbody];eapply IHargs;[eassumption|apply instantiate;[exact hbody|eassumption]|exact run].
Qed.
Lemma replacement:forall e names f b n,(forall c us x,f c us=Some x->annOcc names x=false)->
  annOcc names e=false->annOcc names(replaceApps f b n e)=false.
Proof.
  induction e;intros names f b nfields image he;cbn[replaceApps annOcc]in *;try reflexivity;try exact he.
  - destruct(appHole f b nfields(EConst n l))as[x|]eqn:hx;[|reflexivity].
    unfold appHole in hx;destruct(phApp b(EConst n l)nfields)as[[c us]|];try discriminate;exact(image c us x hx).
  - destruct(appHole f b nfields(EApp e1 e2))as[x|]eqn:hx.
    + unfold appHole in hx;destruct(phApp b(EApp e1 e2)nfields)as[[c us]|];try discriminate;exact(image c us x hx).
    + cbn[annOcc];apply orb_false_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in he as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in he as[hab hc];apply orb_false_iff in hab as[ha hb];rewrite IHe1,IHe2,IHe3 by assumption;reflexivity.
  - apply IHe;assumption.
Qed.
Theorem canonical:forall names us n ty crest,hasFvar ty=false->nestCanonCrest names us n ty=Some crest->annOcc names crest=false.
Proof.
  intros names us n ty crest closed run;unfold nestCanonCrest in run.
  destruct(instPisWith(nestPhs n)ty)as[tail|]eqn:opened;try discriminate;inversion run;subst.
  apply replacement.
  - intros c vs x hx;unfold nestCanonSub in hx;destruct(InductiveBlocks.levelListEq vs us);try discriminate.
    destruct(InductiveBlocks.findNameIdx names c);try discriminate;inversion hx;reflexivity.
  - eapply inst_pis;[|apply from_closed;exact closed|exact opened].
    unfold nestPhs;apply Forall_map,Forall_forall;intros;reflexivity.
Qed.
Theorem crest:forall names us ds holes ty out canon,
  nestCrest names us ds holes ty=Some out->hasFvar ty=false->nestCanonCrest names us(length ds)ty=Some canon->
  nestOcc names 0 0 canon=false->Forall(fun x=>occDeep names x=false)ds->Forall(fun x=>occDeep names x=false)holes->
  occDeep names out=false.
Proof.
  intros names us ds holes ty out canon run closed canonical_run guarded params members.
  unfold nestCrest in run;rewrite canonical_run in run;inversion run;subst out.
  apply MemberNameSyntax.replace_fvars.
  - intros i x image;unfold nestKeyMap in image;destruct(i <? length ds).
    + exact(proj1(Forall_forall _ _)params x(nth_error_In _ _ image)).
    + exact(proj1(Forall_forall _ _)members x(nth_error_In _ _ image)).
  - apply combine;[exact guarded|exact(canonical names us(length ds)ty canon closed canonical_run)].
Qed.
End MemberNameAnnotations.
Print Assumptions MemberNameAnnotations.crest.
