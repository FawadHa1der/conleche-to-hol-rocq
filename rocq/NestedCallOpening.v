(** The actual IH generator opens the full nested positivity path.
    Every generated domain and the returned leaf are related by one
    capture-avoiding substitution to the progressively opened path. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  FlatPosMono U4Slots SourceFrame NestedPosDeriv NestedFieldLeaf RestoredTelescopeSyntax
  RestoredRecursivePath CallSubstitutionSyntax CallOpenedTelescope NestedCallPath CheckedCallTie.
Import ListNotations.
Unset Implicit Arguments.
Module NestedCallOpening.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck FlatPositivityMono
  RestoredTelescopeSyntax CallSubstitutionSyntax.
Lemma restored_field:forall ctx prog nds cur fvs i nd fields field,
  ConstructorU4Slots.FieldsScoped(hiAt ctx(length prog))nds->
  Scoped(hiAt ctx(length prog)+length nds)cur->ClosedImages(nestHoleImg ctx prog)->
  length fvs=length nds->(forall x,In x fvs->exists n ty,x=EFVar n ty)->nth_error nds i=Some nd->
  targetPiDomsWith fvs(replaceFVars(nestHoleImg ctx prog)(closeTelescope nds(hiAt ctx(length prog))cur))=Some fields->
  nth_error fields i=Some field->
  field=replaceFVars(imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs))nd.
Proof.
  intros ctx prog nds cur fvs i nd fields field scopes scoped closed count vars selected opened found.
  rewrite(targetPiDomsWith_restored nds(hiAt ctx(length prog))cur(nestHoleImg ctx prog)fvs scopes scoped closed count(CheckedCallTie.fvars_closed fvs vars))in opened.
  inversion opened;subst fields;pose proof(openedDomains_nth nds(hiAt ctx(length prog))(nestHoleImg ctx prog)fvs count i nd selected)as chosen.
  rewrite found in chosen;inversion chosen;reflexivity.
Qed.
Lemma images_closed:forall xs f d,ClosedImages f->Forall(fun x=>bvarBound x=0)xs->ClosedImages(imagesAfter f d xs).
Proof.
  induction xs;intros f d closed vars;[exact closed|].
  inversion vars;subst;cbn[imagesAfter];apply IHxs;[apply update_closed;assumption|assumption].
Qed.
Theorem opened:forall ctx prog d nf ds leaf,NestedFieldLeaf.Path ctx prog d nf ds leaf->
  Scoped(d+length ds)leaf->forall f D,ClosedImages f->
  openPisAtFvars(length ds)(replaceFVars f nf)D=
  Some(RestoredRecursivePath.restoredVars f d D ds,
    replaceFVars(imagesAfter f d(RestoredRecursivePath.restoredVars f d D ds))leaf).
Proof.
  intros ctx prog d nf ds leaf path scoped f D closed.
  destruct(NestedCallPath.path_telescope _ _ _ _ _ _ path)as[-> fields].
  apply RestoredRecursivePath.restored_open;assumption.
Qed.
Theorem checked_at:forall walkOps walkEnv ops env p tys mc tele major ctx prog nds cur fvs i nd e kind trees,
  (forall dep e nf,SourceFrame.Frame dep e->opWhnf walkOps walkEnv dep e=ret nf->SourceFrame.Frame dep nf)->
  InductiveBlocks.memberNames p=ctxNames ctx->
  ConstructorU4Slots.FieldsScoped(hiAt ctx(length prog))nds->Scoped(hiAt ctx(length prog)+length nds)cur->
  ClosedImages(nestHoleImg ctx prog)->length fvs=length nds->
  (forall x,In x fvs->exists n ty,x=EFVar n ty)->nth_error nds i=Some nd->
  NestedPositivity.PosD walkOps walkEnv ctx(NestedPositivity.field prog(hiAt ctx(length prog)+i)0 e kind nd)trees->
  SourceFrame.Frame(hiAt ctx(length prog)+i)e->forall fields field,
  targetPiDomsWith fvs(replaceFVars(nestHoleImg ctx prog)(closeTelescope nds(hiAt ctx(length prog))cur))=Some fields->
  nth_error fields i=Some field->targetK53 ops env p tys mc tele major field=ret true->forall g c D vs indices,
  ihParts g c(length tele)field D=Some(vs,indices)->
  exists ds leaf,
  NestedFieldLeaf.Path ctx prog(hiAt ctx(length prog)+i)nd ds leaf /\
  SourceFrame.Frame(hiAt ctx(length prog)+i+length ds)leaf /\
  NestedFieldLeaf.Leaf ctx prog leaf trees /\
  nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))leaf=true /\
  length tele=length ds /\length vs=length ds /\
  vs=RestoredRecursivePath.restoredVars
    (imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs))(hiAt ctx(length prog)+i)D ds /\
  (forall j a w,nth_error ds j=Some a->nth_error(map fvarTypeD vs)j=Some w->
    ErasedEq w(substFvars(hiAt ctx(length prog)+i)D(callSubst ctx prog fvs)a)) /\
  (let restored:=replaceFVars(imagesAfter(imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs))
    (hiAt ctx(length prog)+i)vs)leaf in
   indices=skipn(majorNumParams(nth c(genClasses g)defaultMajor))(getAppArgs restored) /\
   ErasedEq restored(substFvars(hiAt ctx(length prog)+i)D(callSubst ctx prog fvs)leaf)).
Proof.
  intros walkOps walkEnv ops env p tys mc tele major ctx prog nds cur fvs i nd e kind trees normal names scopes scoped closed count vars selected deriv framed fields field restored chosen accepted g c D vs indices parts.
  destruct(NestedCallPath.checked_path_at walkOps walkEnv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ normal names scopes scoped closed count vars selected deriv framed fields field restored chosen accepted)
    as[ds[leaf[path[leafscope[kindLeaf[occurs lengthTele]]]]]].
  pose proof(restored_field _ _ _ _ _ _ _ _ _ scopes scoped closed count vars selected restored chosen)as fieldshape.
  assert(closedFields:ClosedImages(imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs))).
  { apply images_closed;[exact closed|apply CheckedCallTie.fvars_closed;intros x inside;apply vars;rewrite <-(firstn_skipn i fvs);apply in_or_app;left;exact inside]. }
  assert(leafbound:Scoped(hiAt ctx(length prog)+i+length ds)leaf).
  { split;[apply SourceFrame.wscoped_range;exact(proj1 leafscope)|exact(proj1(proj2 leafscope))]. }
  unfold ihParts in parts;rewrite fieldshape,lengthTele,(opened _ _ _ _ _ _ path leafbound _ D closedFields)in parts.
  inversion parts;subst vs indices.
  assert(before:i<=length fvs).
  { rewrite count;apply Nat.lt_le_incl;apply nth_error_Some;rewrite selected;discriminate. }
  exists ds,leaf;split;[exact path|split;[exact leafscope|split;[exact kindLeaf|split;[exact occurs|]]]].
  split;[exact lengthTele|split;[apply RestoredRecursivePath.restoredVars_length|split;[reflexivity|split]]].
  - intros j a w left right;rewrite nth_error_map in right.
    destruct(nth_error(RestoredRecursivePath.restoredVars
      (imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs))(hiAt ctx(length prog)+i)D ds)j)as[v|]eqn:foundVar;try discriminate.
    inversion right;subst w;eapply CallOpenedTelescope.selected;[exact before|exact(proj2(NestedCallPath.path_telescope _ _ _ _ _ _ path))|exact left|exact foundVar].
  - split;[reflexivity|apply CallOpenedTelescope.leaf;[exact before|exact(proj1 leafbound)]].
Qed.
Definition checked (ops:CheckerOps)(env:Env):=checked_at ops env ops env.
End NestedCallOpening.
Print Assumptions NestedCallOpening.checked.
