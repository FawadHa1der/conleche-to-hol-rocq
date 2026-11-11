(** Canonical placeholders and the checker's annotated variables have
    identical closed syntax. The executed opening walk reconstructs the
    entire raw constructor telescope, including its returned indices. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity OpenSyntaxFacts
  OpenTyping FlatPosMono FlatTeleAcc FieldWalkFacts NormalTelescopeDomains
  SourceOpenBindings FreeReplacementReading.
Import ListNotations.
Unset Implicit Arguments.
Module CanonicalCrestSyntax.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono.
Lemma replaced_close:forall e f,
  (forall i x,f i=Some x->exists ty,x=EFVar i ty)->forall d k,
  closeN d k(replaceFVars f e)=closeN d k e.
Proof.
  induction e;intros f images d k;cbn[replaceFVars closeN];try reflexivity.
  - destruct(f n)as[x|]eqn:found;[destruct(images n x found)as[ty ->]|];reflexivity.
  - rewrite IHe1,IHe2 by exact images;reflexivity.
  - rewrite IHe1,IHe2 by exact images;reflexivity.
  - rewrite IHe1,IHe2 by exact images;reflexivity.
  - rewrite IHe1,IHe2,IHe3 by exact images;reflexivity.
  - rewrite IHe by exact images;reflexivity.
Qed.
Theorem canonical:forall names us ds holes cty crest,
  SourceOpenBindings.Bound(ds++holes)->nestCrest names us ds holes cty=Some crest->
  exists raw,nestCanonCrest names us(length ds)cty=Some raw /\
    forall d k,closeN d k crest=closeN d k raw.
Proof.
  intros names us ds holes cty crest bound run;unfold nestCrest in run.
  destruct(nestCanonCrest names us(length ds)cty)as[raw|]eqn:canon;try discriminate.
  inversion run;subst crest;exists raw;split;[reflexivity|].
  apply replaced_close;intros i x found.
  rewrite FreeVariableReplacementReading.keyMap_append in found.
  destruct(bound i x found)as[ty[equal rest]];exists ty;exact equal.
Qed.
Theorem opened:forall n e dep vars tail,
  openPisAtFvars n e dep=Some(vars,tail)->Scoped dep e->
  readAt dep e=InductiveBlocks.mkPis
    (FlatTelescopeAccessibility.readFields dep(map fvarTypeD vars))(readAt(dep+n)tail).
Proof.
  induction n;intros e dep vars tail run scope.
  - cbn[openPisAtFvars]in run;inversion run;subst;rewrite Nat.add_0_r;reflexivity.
  - destruct e;cbn[openPisAtFvars]in run;try discriminate.
    destruct(openPisAtFvars n(instantiate1 e2(EFVar dep e1)0)(S dep))as[[vs rest]|]eqn:next;try discriminate.
    inversion run;subst vars tail.
    cbn[map fvarTypeD FlatTelescopeAccessibility.readFields InductiveBlocks.mkPis readAt closeN].
    f_equal.
    pose proof(IHn _ _ _ _ next(scoped_open_body dep e1 e2 scope))as equal.
    unfold readAt at 1 in equal;rewrite closeN_open_binder in equal by(destruct scope;cbn[fvarRange bvarBound]in *;lia).
    replace(S dep+n)with(dep+S n)in equal by lia;exact equal.
Qed.
Theorem fields:forall ops env ctx prog n dep e kinds ads nds rest,
  ConstructorFieldWalk.FieldsD ops env ctx prog n dep e kinds ads nds rest->Scoped dep e->
  readAt dep e=InductiveBlocks.mkPis(FlatTelescopeAccessibility.readFields dep ads)(readAt(dep+n)rest).
Proof.
  intros ops env ctx prog n dep e kinds ads nds rest walk scope.
  destruct(NormalTelescopeDomains.fieldsD_opened _ _ _ _ _ _ _ _ _ _ _ walk)as[vars[run equal]].
  rewrite <-equal;exact(opened n e dep vars rest run scope).
Qed.
End CanonicalCrestSyntax.
Print Assumptions CanonicalCrestSyntax.fields.
