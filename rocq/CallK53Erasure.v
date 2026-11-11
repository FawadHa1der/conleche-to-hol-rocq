(** K53 acceptance ignores only free-variable annotations. Every branch,
    universe comparison and semantic callback remains the same actual
    computation after canonicalizing the guarded parameter arguments. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  ClassFieldFacts CtorCheckFacts CallSubstitutionSyntax CallK53Move CallErasedSyntax ClassMatchErasure.
Import ListNotations.
Unset Implicit Arguments.
Module CallK53Erasure.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck CallSubstitutionSyntax.
Lemma related:forall xs ys,map eraseFVarTys xs=map eraseFVarTys ys->Forall2 ErasedEq xs ys.
Proof.
  induction xs;intros[|y ys]same;try discriminate;[constructor|].
  cbn[map]in same;injection same as first rest;constructor;[exact first|apply IHxs;exact rest].
Qed.
Lemma take:forall xs ys,map eraseFVarTys xs=map eraseFVarTys ys->forall n,
  map eraseFVarTys(firstn n xs)=map eraseFVarTys(firstn n ys).
Proof. intros;rewrite <-!firstn_map,H;reflexivity. Qed.
Lemma drop:forall xs ys,map eraseFVarTys xs=map eraseFVarTys ys->forall n,
  map eraseFVarTys(skipn n xs)=map eraseFVarTys(skipn n ys).
Proof. intros;rewrite <-!skipn_map,H;reflexivity. Qed.
Lemma count:forall xs ys,map eraseFVarTys xs=map eraseFVarTys ys->length xs=length ys.
Proof. intros;pose proof(f_equal(@length Expr)H)as same;rewrite !length_map in same;exact same. Qed.
Theorem checked:forall ops env p tys mc tele major field,
  targetK53 ops env p tys mc tele major field=ret true->forall tele' major' field',
  map eraseFVarTys tele=map eraseFVarTys tele'->ErasedEq major major'->ErasedEq field field'->
  targetK53 ops env p tys mc tele' major' field'=ret true.
Proof.
  intros ops env p tys mc tele major field accepted tele' major' field' teleEq majorEq fieldEq.
  destruct(ClassFieldFacts.targetK53_parts _ _ _ _ _ _ _ _ accepted)
    as[ds[raw[n[us[lvls[strip[head[majorhead[domains[arity[indices[occurs matched]]]]]]]]]]]].
  destruct(CallErasedSyntax.strip_related _ _ _ fieldEq _ _ strip)as[ds'[raw'[strip'[dsEq rawEq]]]].
  pose proof(CallErasedSyntax.named _ _ rawEq _ _ head)as head'.
  pose proof(CallErasedSyntax.named _ _ majorEq _ _ majorhead)as majorhead'.
  pose proof(CallErasedSyntax.arguments _ _ rawEq)as rawArgs.
  pose proof(CallErasedSyntax.arguments _ _ majorEq)as majorArguments.
  assert(domainBool:exprListEq(map eraseFVarTys ds')(map eraseFVarTys tele')=true).
  { apply ConstructorCheckFacts.exprListEq_sound in domains;rewrite <-dsEq,<-teleEq,domains;apply CallK53Move.list_refl. }
  assert(indexBool:exprListEq(map eraseFVarTys(skipn(majorNumParams mc)(getAppArgs raw')))
    (map eraseFVarTys(skipn(majorNumParams mc)(getAppArgs major')))=true).
  { apply ConstructorCheckFacts.exprListEq_sound in indices.
    rewrite <-(drop _ _ rawArgs),<-(drop _ _ majorArguments),indices;apply CallK53Move.list_refl. }
  assert(prefixEq:map eraseFVarTys(firstn(majorNumParams mc)(getAppArgs raw))=
    map eraseFVarTys(firstn(majorNumParams mc)(getAppArgs raw')))by(apply take;exact rawArgs).
  assert(occurs':nestOcc(InductiveBlocks.memberNames p)0 0(mkAppN(EConst n us)(firstn(majorNumParams mc)(getAppArgs raw')))=true).
  { rewrite <-(erased_occ _ (InductiveBlocks.memberNames p)0 0),CallErasedSyntax.apps,<-prefixEq,<-CallErasedSyntax.apps,erased_occ;exact occurs. }
  assert(matched':targetClassMatch ops env p tys(majorOpeners mc)(majorLevels mc)(majorArgs mc)us
    (firstn(majorNumParams mc)(getAppArgs raw'))=ret true).
  { rewrite <-(ClassMatchErasure.checked _ _ _ _ _ _ _ _ _ _(related _ _ prefixEq));exact matched. }
  assert(arity':length(getAppArgs raw')=length(getAppArgs major')).
  { rewrite <-(count _ _ rawArgs),<-(count _ _ majorArguments);exact arity. }
  unfold targetK53;rewrite <-(count _ _ teleEq),strip',domainBool;cbn[negb].
  rewrite head',majorhead',Name_eqb_refl,arity',Nat.eqb_refl,indexBool,occurs';cbn[andb];exact matched'.
Qed.
End CallK53Erasure.
Print Assumptions CallK53Erasure.checked.
