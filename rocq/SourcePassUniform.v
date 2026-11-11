(** Recover the actual uniformity guard for a retained construction
    witness. Its former, constructor and context runs identify the same
    deterministic intermediate states as the accepted block pass. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockTail
  SourceFlatPassWitness CtorWalkFacts BlockHoleFacts.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePassUniform.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Theorem pass:forall ops env raw q ctx holes outs data,
  SourceFlatPassWitness.Facts ops env raw q ctx holes outs data->
  forall actual,checkBlockPass ops env raw(InductiveBlocks.blockRawRec raw)=ret actual->
  nestUniform ctx(passCtors q)=ret tt.
Proof.
  intros ops env raw q ctx holes outs data facts actual run;unfold checkBlockPass in run.
  rewrite(SourceFlatPassWitness.formers _ _ _ _ _ _ _ _ facts)in run;cbn[bind ret fst snd]in run.
  rewrite(SourceFlatPassWitness.groups _ _ _ _ _ _ _ _ facts)in run;cbn[bind ret fst snd]in run.
  rewrite(SourceFlatPassWitness.context _ _ _ _ _ _ _ _ facts)in run;cbn[bind ret fst snd]in run.
  apply bind_ok in run as[[reading classes][class_run run]].
  apply bind_ok in run as[[kinds[normals state]][positive run]].
  destruct(ConstructorWalkFacts.checkBlockPositivity_run _ _ _ _ _ _ _ _ _ positive)
    as[ctx'[holes'[outputs[context'[uniform rest]]]]].
  rewrite(SourceFlatPassWitness.context _ _ _ _ _ _ _ _ facts)in context'.
  inversion context';subst;exact uniform.
Qed.
Theorem block:forall ops env raw q ctx holes outs data,
  SourceFlatPassWitness.Facts ops env raw q ctx holes outs data->
  forall decl out,checkBlock ops env decl raw=ret out->nestUniform ctx(passCtors q)=ret tt.
Proof.
  intros ops env raw q ctx holes outs data facts decl out accepted.
  destruct(checkBlock_run _ _ _ _ _ accepted)as[_[_[actual[run tail]]]].
  exact(pass ops env raw q ctx holes outs data facts actual run).
Qed.
Theorem canonical:forall ctx css,nestUniform ctx css=ret tt->forall cs ctor nf,
  In cs css->In(ctor,nf)cs->cv_lparams ctor=ctxLps ctx->
  exists crest,nestCanonCrest(ctxNames ctx)(map LParam(cv_lparams ctor))(ctxNumParams ctx)(cv_type ctor)=Some crest /\
    nestOcc(ctxNames ctx)0 0 crest=false.
Proof.
  intros ctx css uniform cs ctor nf row item levels.
  pose proof(nestUniform_inv ctx css uniform cs(ctor,nf)row item)as guard.
  cbn[fst]in guard;unfold nestUniformOk,nestRootCanon in guard;apply andb_true_iff in guard as[_ guard].
  rewrite levels,BlockHoleFacts.instantiateLevels_identity in guard.
  rewrite levels;destruct(nestCanonCrest(ctxNames ctx)(map LParam(ctxLps ctx))(ctxNumParams ctx)(cv_type ctor))as[crest|]eqn:canon;try discriminate.
  exists crest;split;[reflexivity|apply negb_true_iff;exact guard].
Qed.
End SourcePassUniform.
Print Assumptions SourcePassUniform.block.
