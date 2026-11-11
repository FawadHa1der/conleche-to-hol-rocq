(** Actual classNodesAgree/targetK53 acceptance ties a restored recorded
    field to its walk-side tower under one substitution. Universe and
    parameter comparisons remain the executed targetClassMatch run;
    acceptance does not assert equality of the entire original major. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  FlatPosMono U4Slots RestoredTelescopeSyntax ClassFieldFacts CtorCheckFacts
  CallSubstitutionSyntax CallTelescopeTie.
Import ListNotations.
Unset Implicit Arguments.
Module CheckedCallTie.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck FlatPositivityMono
  RestoredTelescopeSyntax CallSubstitutionSyntax CallTelescopeTie.
Lemma fields_nth:forall fs d,ConstructorU4Slots.FieldsScoped d fs->forall i e,
  nth_error fs i=Some e->Scoped(d+i)e.
Proof.
  induction fs as[|a fs IH];intros d fields[|i]e selected;try discriminate.
  - inversion selected;subst;rewrite Nat.add_0_r;exact(proj1 fields).
  - replace(d+S i)with(S d+i)by lia;exact(IH(S d)(proj2 fields)i e selected).
Qed.
Lemma tail_notPi:forall e,NotPi(snd(InductiveBlocks.piBinders e)).
Proof.
  induction e;try(intros a b h;discriminate).
  cbn[InductiveBlocks.piBinders];destruct(InductiveBlocks.piBinders e2);exact IHe2.
Qed.
Lemma constant_notPi:forall e n us,getAppFn e=EConst n us->NotPi e.
Proof. intros e n us head a b ->;discriminate. Qed.
Lemma fvars_closed:forall xs,(forall x,In x xs->exists n ty,x=EFVar n ty)->Forall(fun x=>bvarBound x=0)xs.
Proof. intros xs vars;apply Forall_forall;intros x inside;destruct(vars x inside)as[n[ty ->]];reflexivity. Qed.
Theorem checked:forall ops env p tys mc tele major ctx prog nds cur fvs i nd D,
  ConstructorU4Slots.FieldsScoped(hiAt ctx(length prog))nds->
  Scoped(hiAt ctx(length prog)+length nds)cur->
  ClosedImages(nestHoleImg ctx prog)->length fvs=length nds->
  (forall x,In x fvs->exists n ty,x=EFVar n ty)->nth_error nds i=Some nd->
  forall fields field,
  targetPiDomsWith fvs(replaceFVars(nestHoleImg ctx prog)(closeTelescope nds(hiAt ctx(length prog))cur))=Some fields->
  nth_error fields i=Some field->targetK53 ops env p tys mc tele major field=ret true->
  exists leaf n us vs,
    getAppFn leaf=EConst n us /\getAppFn major=EConst n vs /\
    length tele=length(fst(InductiveBlocks.piBinders nd)) /\
    (forall l a b,nth_error tele l=Some a->nth_error(fst(InductiveBlocks.piBinders nd))l=Some b->
      ErasedEq a(substFvars(hiAt ctx(length prog)+i)D(callSubst ctx prog fvs)b)) /\
    ErasedEq leaf(substFvars(hiAt ctx(length prog)+i)D(callSubst ctx prog fvs)(snd(InductiveBlocks.piBinders nd))) /\
    length(getAppArgs leaf)=length(getAppArgs major) /\
    exprListEq(map eraseFVarTys(skipn(majorNumParams mc)(getAppArgs leaf)))
      (map eraseFVarTys(skipn(majorNumParams mc)(getAppArgs major)))=true /\
    nestOcc(InductiveBlocks.memberNames p)0 0(mkAppN(EConst n us)(firstn(majorNumParams mc)(getAppArgs leaf)))=true /\
    targetClassMatch ops env p tys(majorOpeners mc)(majorLevels mc)(majorArgs mc)us
      (firstn(majorNumParams mc)(getAppArgs leaf))=ret true.
Proof.
  intros ops env p tys mc tele major ctx prog nds cur fvs i nd D scopes scoped closed count vars selected fields field opened found accepted.
  rewrite(targetPiDomsWith_restored nds(hiAt ctx(length prog))cur(nestHoleImg ctx prog)fvs scopes scoped closed count(fvars_closed fvs vars))in opened.
  inversion opened;subst fields.
  pose proof(openedDomains_nth nds(hiAt ctx(length prog))(nestHoleImg ctx prog)fvs count i nd selected)as restored.
  rewrite found in restored;inversion restored;subst field.
  destruct(ClassFieldFacts.targetK53_parts _ _ _ _ _ _ _ _ accepted)as[tele'[leaf[n[us[vs[strip[head[majorhead[domains[args[indices[occurrence matched]]]]]]]]]]]].
  destruct(InductiveBlocks.stripPis_rebuild _ _ _ _ strip)as[arity rebuild].
  apply ConstructorCheckFacts.exprListEq_sound in domains.
  assert(equal:ErasedEq(replaceFVars(imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs))nd)
    (InductiveBlocks.mkPis tele leaf)).
  { rewrite <-rebuild;unfold ErasedEq;rewrite !erased_pis,domains;reflexivity. }
  assert(counti:i<=length fvs).
  { rewrite count;pose proof(nth_error_Some nds i)as bound;assert(i<length nds)by(apply bound;rewrite selected;discriminate);lia. }
  destruct(callTie ctx prog fvs i D vars counti nd tele(fst(InductiveBlocks.piBinders nd))leaf(snd(InductiveBlocks.piBinders nd))
    (proj1(fields_nth nds(hiAt ctx(length prog))scopes i nd selected))equal
    (eq_sym(InductiveBlocks.piBinders_rebuild nd))(constant_notPi leaf n us head)(tail_notPi nd))as[lengths[telescope tied]].
  exists leaf,n,us,vs;repeat split;assumption.
Qed.
Theorem class_checked:forall ops env p tys mc tele major ctx prog nds cur fvs i nd D es entry,
  ConstructorU4Slots.FieldsScoped(hiAt ctx(length prog))nds->
  Scoped(hiAt ctx(length prog)+length nds)cur->ClosedImages(nestHoleImg ctx prog)->
  length fvs=length nds->(forall x,In x fvs->exists n ty,x=EFVar n ty)->nth_error nds i=Some nd->
  In entry es->nfType entry=replaceFVars(nestHoleImg ctx prog)(closeTelescope nds(hiAt ctx(length prog))cur)->
  classNodesAgree ops env p tys mc tele major fvs i es=ret tt->
  exists leaf n us vs,
    getAppFn leaf=EConst n us /\getAppFn major=EConst n vs /\
    length tele=length(fst(InductiveBlocks.piBinders nd)) /\
    (forall l a b,nth_error tele l=Some a->nth_error(fst(InductiveBlocks.piBinders nd))l=Some b->
      ErasedEq a(substFvars(hiAt ctx(length prog)+i)D(callSubst ctx prog fvs)b)) /\
    ErasedEq leaf(substFvars(hiAt ctx(length prog)+i)D(callSubst ctx prog fvs)(snd(InductiveBlocks.piBinders nd))) /\
    length(getAppArgs leaf)=length(getAppArgs major) /\
    exprListEq(map eraseFVarTys(skipn(majorNumParams mc)(getAppArgs leaf)))
      (map eraseFVarTys(skipn(majorNumParams mc)(getAppArgs major)))=true /\
    nestOcc(InductiveBlocks.memberNames p)0 0(mkAppN(EConst n us)(firstn(majorNumParams mc)(getAppArgs leaf)))=true /\
    targetClassMatch ops env p tys(majorOpeners mc)(majorLevels mc)(majorArgs mc)us
      (firstn(majorNumParams mc)(getAppArgs leaf))=ret true.
Proof.
  intros ops env p tys mc tele major ctx prog nds cur fvs i nd D es entry scopes scoped closed count vars selected inside shape run.
  destruct(ClassFieldFacts.classNodesAgree_rows _ _ _ _ _ _ _ _ _ _ run entry inside)as[fields[field[opened[found accepted]]]].
  rewrite shape in opened;eapply checked;eassumption.
Qed.
End CheckedCallTie.
Print Assumptions CheckedCallTie.class_checked.
