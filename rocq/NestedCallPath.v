(** A checked recursive call follows the full positivity path. K53's
    occurrence guard rules out the ordinary hole-free leaf; thus its Pi
    count is exactly the walk path length, including nested containers. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  FlatPosMono U4Slots SourceFrame NestedPosDeriv NestedFieldLeaf RestoredTelescopeSyntax
  CallSubstitutionSyntax CallTelescopeTie CallOccurrenceSyntax CheckedCallTie.
Import ListNotations.
Unset Implicit Arguments.
Module NestedCallPath.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck FlatPositivityMono
  RestoredTelescopeSyntax CallSubstitutionSyntax CallTelescopeTie.
Lemma path_telescope:forall ctx prog dep nf ds leaf,NestedFieldLeaf.Path ctx prog dep nf ds leaf->
  nf=closeTelescope ds dep leaf /\ConstructorU4Slots.FieldsScoped dep ds.
Proof.
  intros ctx prog dep nf ds leaf path;induction path.
  - split;[reflexivity|exact I].
  - destruct IHpath as[shape fields];split;[cbn[closeTelescope];rewrite <-shape;reflexivity|split;assumption].
Qed.
Lemma path_free:forall ctx prog dep nf ds leaf,NestedFieldLeaf.Path ctx prog dep nf ds leaf->
  hiAt ctx(length prog)<=dep->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))leaf=false->
  nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))nf=false.
Proof.
  intros ctx prog dep nf ds leaf path;induction path as[dep leaf|dep a nf ds leaf ha hn hf path IH];intros high free;[exact free|].
  cbn[nestOcc];rewrite CallOccurrenceSyntax.abstract by exact high;rewrite hf,IH by(assumption||lia);reflexivity.
Qed.
Lemma count_forall:forall a b,length(fst(InductiveBlocks.piBinders(EForall a b)))=S(length(fst(InductiveBlocks.piBinders b))).
Proof. intros;cbn[InductiveBlocks.piBinders];destruct(InductiveBlocks.piBinders b);reflexivity. Qed.
Lemma count_abstract:forall e d k,length(fst(InductiveBlocks.piBinders(abstract1 e d k)))=
  length(fst(InductiveBlocks.piBinders e)).
Proof.
  induction e;intros d k;cbn[abstract1];try reflexivity.
  - destruct(n=?d);reflexivity.
  - rewrite !count_forall,IHe2;reflexivity.
Qed.
Lemma path_count:forall ctx prog dep nf ds leaf,NestedFieldLeaf.Path ctx prog dep nf ds leaf->
  length(fst(InductiveBlocks.piBinders nf))=length ds+length(fst(InductiveBlocks.piBinders leaf)).
Proof.
  intros ctx prog dep nf ds leaf path;induction path;[reflexivity|].
  rewrite count_forall,count_abstract,IHpath;reflexivity.
Qed.
Lemma head_notPi:forall e h,getAppFn e=h->(forall a b,h<>EForall a b)->NotPi e.
Proof. intros e h head noPi a b ->;apply(noPi a b);symmetry;exact head. Qed.
Theorem leaf_notPi:forall ctx prog leaf trees,NestedFieldLeaf.Leaf ctx prog leaf trees->
  nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))leaf=true->NotPi leaf.
Proof.
  intros ctx prog leaf trees kind occurs.
  destruct kind as[[i[ty[head rest]]]|[[i[ty[h[head rest]]]]|[[n[us[np[cs[t[head rest]]]]]]|free]]].
  - eapply head_notPi;[exact head|intros a b h;discriminate].
  - eapply head_notPi;[exact head|intros a b h';discriminate].
  - eapply head_notPi;[exact head|intros a b h;discriminate].
  - rewrite free in occurs;discriminate.
Qed.
Lemma notPi_count:forall e,NotPi e->length(fst(InductiveBlocks.piBinders e))=0.
Proof. intros e noPi;destruct e;try reflexivity;exfalso;apply(noPi e1 e2);reflexivity. Qed.
Theorem checked_path_at:forall walkOps walkEnv ops env p tys mc tele major ctx prog nds cur fvs i nd e kind trees,
  (forall dep e nf,SourceFrame.Frame dep e->opWhnf walkOps walkEnv dep e=ret nf->SourceFrame.Frame dep nf)->
  InductiveBlocks.memberNames p=ctxNames ctx->
  ConstructorU4Slots.FieldsScoped(hiAt ctx(length prog))nds->Scoped(hiAt ctx(length prog)+length nds)cur->
  ClosedImages(nestHoleImg ctx prog)->length fvs=length nds->
  (forall x,In x fvs->exists n ty,x=EFVar n ty)->nth_error nds i=Some nd->
  NestedPositivity.PosD walkOps walkEnv ctx(NestedPositivity.field prog(hiAt ctx(length prog)+i)0 e kind nd)trees->
  SourceFrame.Frame(hiAt ctx(length prog)+i)e->
  forall fields field,
  targetPiDomsWith fvs(replaceFVars(nestHoleImg ctx prog)(closeTelescope nds(hiAt ctx(length prog))cur))=Some fields->
  nth_error fields i=Some field->targetK53 ops env p tys mc tele major field=ret true->
  exists ds leaf,NestedFieldLeaf.Path ctx prog(hiAt ctx(length prog)+i)nd ds leaf /\
    SourceFrame.Frame(hiAt ctx(length prog)+i+length ds)leaf /\
    NestedFieldLeaf.Leaf ctx prog leaf trees /\
    nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))leaf=true /\
    length tele=length ds.
Proof.
  intros walkOps walkEnv ops env p tys mc tele major ctx prog nds cur fvs i nd e kind trees normal names scopes scoped closed count vars selected deriv framed fields field opened found accepted.
  destruct(NestedFieldLeaf.derived walkOps walkEnv ctx normal _ _ deriv framed)as[ds[leaf[path[scope leafkind]]]].
  assert(restored:field=replaceFVars(imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs))nd).
  { rewrite(targetPiDomsWith_restored nds(hiAt ctx(length prog))cur(nestHoleImg ctx prog)fvs scopes scoped closed count(CheckedCallTie.fvars_closed fvs vars))in opened.
    inversion opened;subst fields;pose proof(openedDomains_nth nds(hiAt ctx(length prog))(nestHoleImg ctx prog)fvs count i nd selected)as chosen.
    rewrite found in chosen;inversion chosen;reflexivity. }
  assert(occurs:nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))leaf=true).
  { destruct(nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))leaf)eqn:occ;[reflexivity|].
    pose proof(path_free _ _ _ _ _ _ path ltac:(lia)occ)as free.
    assert(images:CallOccurrenceSyntax.Safe(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))
      (imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs))).
    { apply CallOccurrenceSyntax.fields_safe;[apply CallOccurrenceSyntax.holes_safe|lia|].
      apply Forall_forall;intros x inside;assert(insideF:In x fvs).
      { rewrite <-(firstn_skipn i fvs);apply in_or_app;left;exact inside. }
      destruct(vars x insideF)as[v[ty ->]];reflexivity. }
    pose proof(CallOccurrenceSyntax.replace_free _ _ _ _ images nd free)as no;
      rewrite <-restored in no.
    pose proof(CallOccurrenceSyntax.k53_mentions _ _ _ _ _ _ _ _ accepted)as yes;rewrite names,no in yes;discriminate. }
  destruct(CheckedCallTie.checked ops env p tys mc tele major ctx prog nds cur fvs i nd 0 scopes scoped closed count vars selected
    fields field opened found accepted)as[x[n[us[vs[h1[h2[lengths rest]]]]]]].
  exists ds,leaf;split;[exact path|split;[exact scope|split;[exact leafkind|split;[exact occurs|]]]].
  rewrite lengths,path_count with(ctx:=ctx)(prog:=prog)(dep:=hiAt ctx(length prog)+i)(ds:=ds)(leaf:=leaf)by exact path.
  rewrite notPi_count by(exact(leaf_notPi ctx prog leaf trees leafkind occurs));lia.
Qed.
Definition checked_path (ops:CheckerOps)(env:Env):=checked_path_at ops env ops env.
End NestedCallPath.
Print Assumptions NestedCallPath.checked_path.
