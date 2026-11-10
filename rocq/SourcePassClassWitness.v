(** An actual flat root pass retains its class and seeding runs. Root
    flatness fixes the pre-seeding table; auxiliary seeding is recorded
    explicitly and is not silently identified with the root table. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail
  CtorWalkFacts CtorDataExtraction FlatBlockAccess FlatRecordedData FlatStateTable SourceFlatPassWitness.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePassClassWitness.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall.
Module B:=InductiveBlocks.
Module W:=SourceFlatPassWitness.
Record Facts ops env rawp q ctx holes outs ds:Prop:={
  root:W.Facts ops env rawp q ctx holes outs ds;
  parameters:passParams q=ctxParams ctx;
  classes:checkBlockClasses ops(passEnv q)(passShape q)(ctxParams ctx)(passCtors q)=ret(passReading q,passClasses q);
  seeded:exists st,nestSeeds ops(passEnv q)ctx(classSeeds ctx holes(passClasses q))
    (mkNestState[][](FlatRecordedData.block ctx(passCtors q)ds))=ret st /\passTable q=stateCtorNfs st
}.
Theorem extract:forall ops env rawp q,checkBlockPass ops env rawp(B.blockRawRec rawp)=ret q->nestKindsFlat(passKinds q)=true->
  exists ctx holes outs ds,Facts ops env rawp q ctx holes outs ds.
Proof.
  intros ops env rawp q hr hflat;unfold checkBlockPass in hr.
  apply bind_ok in hr as[[env1[cvs p]][hi hr]];apply bind_ok in hr as[[ctors sorts][hg hr]];
    apply bind_ok in hr as[[ctx holes][hc hr]];apply bind_ok in hr as[[read majors][hclasses hr]];
    apply bind_ok in hr as[[kinds[nfs st]][hp hr]];apply bind_ok in hr as[st'[hseeds hr]].
  inversion hr;subst q;cbn[passKinds]in hflat.
  destruct(ConstructorWalkFacts.checkBlockPositivity_run _ _ _ _ _ _ _ _ _ hp)
    as[ctx'[holes'[outs[hctx[hu[hroot[ha[hk hn]]]]]]]].
  rewrite hc in hctx;inversion hctx;subst ctx' holes';rewrite hk in hflat.
  pose proof(ConstructorDataExtraction.kindsFlat_outputs outs hflat)as houts.
  destruct(ConstructorDataExtraction.nestRoot_flat_data ops env1 ctx holes ctors emptyState outs st hroot houts)as[ds hd].
  assert(hst:st=mkNestState[][](FlatRecordedData.block ctx ctors ds)).
  { rewrite(FlatStateTable.nestRoot_state ops env1 ctx holes ctors emptyState outs st hroot houts),
      (FlatRecordedData.block_entries ops env1 ctx holes ctors outs ds hd);reflexivity. }
  exists ctx,holes,outs,ds;constructor.
  - constructor;assumption.
  - reflexivity.
  - exact hclasses.
  - exists st';split;[cbn[passEnv passClasses passCtors];rewrite <-hst;exact hseeds|reflexivity].
Qed.
Theorem own_table:forall ops env rawp q ctx holes outs ds,
  Facts ops env rawp q ctx holes outs ds->
  Forall(fun m=>exists t,majorMember m=Some t)(passClasses q)->
  passTable q=FlatRecordedData.block ctx(passCtors q)ds.
Proof.
  intros ops env rawp q ctx holes outs ds hf own;destruct(seeded _ _ _ _ _ _ _ _ hf)as[st[hs ht]].
  rewrite(FlatRecordedData.own_seeds_state ops(passEnv q)ctx holes(passClasses q)_ st own hs)in ht;exact ht.
Qed.
End SourcePassClassWitness.
Print Assumptions SourcePassClassWitness.extract.
Print Assumptions SourcePassClassWitness.own_table.
