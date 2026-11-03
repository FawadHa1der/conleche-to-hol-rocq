(** Restoring member holes and renaming field variables cannot create a
    recursive occurrence in a field checked ordinary. This rules out
    generated IH metadata for ordinary positivity fields. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity FlatPosDeriv FieldInvariants
  RestoredTelescopeSyntax RestoredTelescopeReading RestoredFieldPaths.
Import ListNotations.
Unset Implicit Arguments.
Module OrdinaryRestoration.
Import BlockInstallation BlockPositivity FlatPositivity RestoredTelescopeSyntax RestoredTelescopeReading.
Definition NoNamedImages names lo hi f:=forall i,~(lo<=i /\ i<hi)->forall e,f i=Some e->nestOcc names 0 0 e=false.
Theorem replace_noocc:forall e names lo hi f,
  nestOcc names lo hi e=false->NoNamedImages names lo hi f->nestOcc names 0 0(replaceFVars f e)=false.
Proof.
  induction e;intros names lo hi f he hf;cbn[nestOcc replaceFVars]in *;try exact he;try reflexivity.
  - destruct(f n)as[x|]eqn:hx;[apply(hf n);[|exact hx]|cbn[nestOcc];destruct n;reflexivity].
    intros[hl hh];assert(hlo:(lo<=?n)=true)by(apply Nat.leb_le;exact hl);assert(hhi:(n <? hi)=true)by(apply Nat.ltb_lt;exact hh);rewrite hlo,hhi in he;discriminate.
  - apply orb_false_iff in he as[ha hb];rewrite(IHe1 names lo hi f ha hf),(IHe2 names lo hi f hb hf);reflexivity.
  - apply orb_false_iff in he as[ha hb];rewrite(IHe1 names lo hi f ha hf),(IHe2 names lo hi f hb hf);reflexivity.
  - apply orb_false_iff in he as[ha hb];rewrite(IHe1 names lo hi f ha hf),(IHe2 names lo hi f hb hf);reflexivity.
  - apply orb_false_iff in he as[hab hc];apply orb_false_iff in hab as[ha hb];rewrite(IHe1 names lo hi f ha hf),(IHe2 names lo hi f hb hf),(IHe3 names lo hi f hc hf);reflexivity.
  - exact(IHe names lo hi f he hf).
Qed.
Lemma root_no_named:forall ctx,NoNamedImages(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx 0)(nestHoleImg ctx[]).
Proof.
  intros ctx i hn e he;cbn[nestHoleImg]in he;destruct((ctxNumParams ctx<=?i)&&(i <? hiAt ctx 0))eqn:hb;[|discriminate].
  apply andb_true_iff in hb as[hl hh];apply Nat.leb_le in hl;apply Nat.ltb_lt in hh;contradiction(hn(conj hl hh)).
Qed.
Lemma update_no_named:forall names lo hi f d v,NoNamedImages names lo hi f->nestOcc names 0 0 v=false->
  NoNamedImages names lo hi(update f d v).
Proof. intros names lo hi f d v hf hv i hn e he;unfold update in he;destruct(i=?d);[inversion he;subst;exact hv|exact(hf i hn e he)]. Qed.
Theorem imagesAfter_no_named:forall xs names lo hi f ds,
  NoNamedImages names lo hi f->Forall(fun x=>nestOcc names 0 0 x=false)xs->NoNamedImages names lo hi(imagesAfter f ds xs).
Proof.
  induction xs as[|x xs ih];intros names lo hi f ds hf hx;[exact hf|].
  inversion hx;subst;cbn[imagesAfter];apply ih;[apply update_no_named;assumption|assumption].
Qed.
Lemma openers_noocc:forall xs dt names,Openers dt xs->Forall(fun x=>nestOcc names 0 0 x=false)xs.
Proof.
  induction xs as[|x xs ih];intros dt names hx;[constructor|].
  destruct hx as[[ty ->]hx];constructor;[cbn[nestOcc];destruct dt;reflexivity|exact(ih(S dt)names hx)].
Qed.
Theorem ordinary_field:forall ops env ctx dep a nf,
  FlatD ops env ctx[]dep 0 a Ordinary nf->forall dt fvs j,Openers dt fvs->
  nestOcc(ctxNames ctx)0 0(replaceFVars(imagesAfter(nestHoleImg ctx[])(hiAt ctx 0)(firstn j fvs))nf)=false.
Proof.
  intros ops env ctx dep a nf hd dt fvs j hv;apply(replace_noocc nf(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx 0)).
  - exact(ConstructorFieldInvariants.flatD_ordinary_noocc ops env ctx[]dep 0 a Ordinary nf hd eq_refl).
  - apply imagesAfter_no_named;[apply root_no_named|apply RestoredFieldPaths.forall_firstn;exact(openers_noocc fvs dt(ctxNames ctx)hv)].
Qed.
Theorem flat_kind_cases:forall ops env ctx prog dep kb a kind nf,
  FlatD ops env ctx prog dep kb a kind nf->kind=Ordinary \/ exists t,kind=Recursive t \/ kind=Reflexive t.
Proof.
  intros ops env ctx prog dep kb a kind nf hd;induction hd;[left;reflexivity|exact IHhd|right;exists(i-ctxNumParams ctx);destruct(kb=?0);auto].
Qed.
End OrdinaryRestoration.
Print Assumptions OrdinaryRestoration.ordinary_field.
