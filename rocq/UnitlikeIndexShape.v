(** The unitlike index-count capability agrees with the actual checked
    former telescope, including the retained parameter count. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity FormerCheckFacts FormerLookupFacts BlockHoleFacts.
Import ListNotations.
Unset Implicit Arguments.
Module UnitlikeIndexShape.
Import BlockInstallation BlockPositivity.
Module B:=InductiveBlocks.
Lemma index_zero:forall p m r,caps_unitlike(B.blockCapsAt p m r)=true->B.ms_nIdx(nth m(B.bs_members p)B.defaultMember)=0.
Proof.
  intros p m r;unfold B.blockCapsAt;destruct(B.ms_ctors(nth m(B.bs_members p)B.defaultMember))as[|ca[|cb cs]];
    cbn[caps_unitlike];intro hu;try discriminate.
  apply andb_true_iff in hu as[hu hr];apply andb_true_iff in hu as[hi hf];apply Nat.eqb_eq in hi;exact hi.
Qed.
Section Accepted.
Variables(ops:CheckerOps)(env0 env1:Env)(rawp p:B.BlockShape)(r:bool)(cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr).
Hypothesis accepted:checkBlockInds ops env0 rawp r=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Theorem indices:forall m,m<length(ctxNames ctx)->caps_unitlike(B.blockCapsAt p m r)=true->
  FormerCheckFacts.indices(ctxNumParams ctx)(nth m cvs B.defaultCV)=[].
Proof.
  intros m hm hu;pose proof(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ accepted context_run)as hn.
  assert(hmc:m<length cvs)by(rewrite <-hn,length_map in hm;exact hm).
  destruct(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ accepted)as[h1[hmem[hparam hitems]]].
  destruct(hitems m(nth m cvs B.defaultCV)(nth_error_nth' _ _ hmc))as[ms[hms[ht more]]].
  pose proof(proj1(proj2(FormerCheckFacts.checkBlockTele_telescope _ _ _ _ _ _ ht)))as hlen.
  assert(hz:B.ms_nIdx ms=0).
  { pose proof(index_zero p m r hu)as hz;rewrite hmem,(nth_error_nth _ _ B.defaultMember hms)in hz;exact hz. }
  apply length_zero_iff_nil;rewrite(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)))),hparam,hlen;exact hz.
Qed.
Theorem parameters_length:forall m,m<length(ctxNames ctx)->
  length(FormerCheckFacts.parameters(ctxNumParams ctx)(nth m cvs B.defaultCV))=ctxNumParams ctx.
Proof.
  intros m hm;pose proof(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ accepted context_run)as hn.
  assert(hmc:m<length cvs)by(rewrite <-hn,length_map in hm;exact hm).
  destruct(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ accepted)as[h1[hmem[hparam hitems]]].
  destruct(hitems m(nth m cvs B.defaultCV)(nth_error_nth' _ _ hmc))as[ms[hms[ht more]]].
  rewrite(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)))),hparam.
  exact(proj1(FormerCheckFacts.checkBlockTele_telescope _ _ _ _ _ _ ht)).
Qed.
End Accepted.
End UnitlikeIndexShape.
Print Assumptions UnitlikeIndexShape.indices.
