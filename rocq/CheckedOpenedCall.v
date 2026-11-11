(** The executed K53 comparison supplies the named call target and the
    opened index correspondence. The parameter/universe match remains
    the actual checker run, rather than an unsupported syntax equality. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockRecursor BlockRecCheck CtorCheckFacts
  ClassFieldFacts CallSubstitutionSyntax CallHeadOpening CallIndexOpening.
Import ListNotations.
Unset Implicit Arguments.
Module CheckedOpenedCall.
Import BlockInstallation BlockRecursors GeneratedRecursorCheck CallSubstitutionSyntax.
Lemma strip_mkPis:forall tele leaf,
  InductiveBlocks.stripPis(length tele)(InductiveBlocks.mkPis tele leaf)=Some(tele,leaf).
Proof. induction tele;intro;[reflexivity|cbn[length InductiveBlocks.mkPis InductiveBlocks.stripPis];rewrite IHtele;reflexivity]. Qed.
Theorem checked:forall ops env p tys mc tele major field,
  targetK53 ops env p tys mc tele major field=ret true->forall D vs leaf ws target,
  openPisAtFvars(length tele)field D=Some(vs,leaf)->
  openPisAtFvars(length tele)(InductiveBlocks.mkPis tele major)D=Some(ws,target)->
  exists raw n us lvls,
  getAppFn leaf=EConst n us /\getAppFn target=EConst n lvls /\
  length(getAppArgs leaf)=length(getAppArgs target) /\
  map eraseFVarTys(skipn(majorNumParams mc)(getAppArgs leaf))=
    map eraseFVarTys(skipn(majorNumParams mc)(getAppArgs target)) /\
  getAppFn raw=EConst n us /\
  targetClassMatch ops env p tys(majorOpeners mc)(majorLevels mc)(majorArgs mc)us
    (firstn(majorNumParams mc)(getAppArgs raw))=ret true.
Proof.
  intros ops env p tys mc tele major field accepted D vs leaf ws target left right.
  destruct(ClassFieldFacts.targetK53_parts _ _ _ _ _ _ _ _ accepted)
    as[tele'[raw[n[us[lvls[strip[head[majorhead[domains[arity[indices[occurs matched]]]]]]]]]]]].
  destruct(CallHeadOpening.checked _ _ _ _ _ _ _ _ _ strip head left)as[leafhead leafarity].
  destruct(CallHeadOpening.checked _ _ _ _ _ _ _ _ _(strip_mkPis tele major)majorhead right)as[targethead targetarity].
  assert(equal:map eraseFVarTys(skipn(majorNumParams mc)(getAppArgs leaf))=
    map eraseFVarTys(skipn(majorNumParams mc)(getAppArgs target))).
  { assert(tied:CallIndexOpening.Indices(majorNumParams mc)raw major).
    { split;[exists n,us;exact head|split;[exists n,lvls;exact majorhead|apply ConstructorCheckFacts.exprListEq_sound;exact indices]]. }
    exact(proj2(proj2(CallIndexOpening.opened _ _ _ _ _ _ _ _ _
      (CallIndexOpening.strips _ _ _ _ _ _ _ _ strip(strip_mkPis tele major)tied)left right))). }
  exists raw,n,us,lvls;split;[exact leafhead|split;[exact targethead|split;[congruence|split;[exact equal|split;assumption]]]].
Qed.
Theorem index_at:forall np leaf target,
  map eraseFVarTys(skipn np(getAppArgs leaf))=map eraseFVarTys(skipn np(getAppArgs target))->
  forall j a b,nth_error(skipn np(getAppArgs leaf))j=Some a->
  nth_error(skipn np(getAppArgs target))j=Some b->ErasedEq a b.
Proof.
  intros np leaf target equal j a b left right.
  pose proof(f_equal(fun xs=>nth_error xs j)equal)as item;cbn beta in item;rewrite !nth_error_map,left,right in item;injection item;intro;exact H.
Qed.
End CheckedOpenedCall.
Print Assumptions CheckedOpenedCall.checked.
