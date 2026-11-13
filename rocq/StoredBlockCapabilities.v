(** Capability syntax follows from the checked block's exact member and
    constructor metadata. Both construction routes instantiate this lemma. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockPositivity StoredLfpDatum StoredCapabilitySyntax StoredKLinks.
Import ListNotations.
Unset Implicit Arguments.
Module StoredBlockCapabilities.
Import BlockPositivity.
Section Construction.
Context{V:Type}.
Variables(env:Env)(datum:StoredLfpDatum.Data V)(p:InductiveBlocks.BlockShape)(ctx:NestCtx)
  (recursive:bool)(cvs:list ConstantVal)(ctors:list(list(ConstantVal*nat))).
Hypothesis sort:ctxSort ctx=InductiveBlocks.bs_resSort p.
Hypothesis declared:Level_allParamsDefined(ctxLps ctx)(ctxSort ctx)=true.
Hypothesis level:forall phi,StoredLfpDatum.level datum phi=Level_eval phi(ctxSort ctx).
Hypothesis member_lookup:forall m,m<StoredLfpDatum.members datum->
  Env_find env(StoredLfpDatum.member datum m)=Some(CIInd(nth m cvs InductiveBlocks.defaultCV)(InductiveBlocks.blockCapsAt p m recursive)).
Hypothesis member_levels:forall m,m<StoredLfpDatum.members datum->cv_lparams(nth m cvs InductiveBlocks.defaultCV)=ctxLps ctx.
Hypothesis row:forall m,m<StoredLfpDatum.members datum->
  nth_error ctors m=Some(InductiveBlocks.ms_ctors(nth m(InductiveBlocks.bs_members p)InductiveBlocks.defaultMember)).
Hypothesis row_count:forall m cs,nth_error ctors m=Some cs->length cs=StoredLfpDatum.constructorCount datum m.
Hypothesis constructor_name:forall m cs,nth_error ctors m=Some cs->forall j cv nf,
  nth_error cs j=Some(cv,nf)->StoredLfpDatum.constructorName datum m j=cv_name cv.
Hypothesis constructor_lookup:forall m cs,nth_error ctors m=Some cs->forall j cv nf,
  nth_error cs j=Some(cv,nf)->Env_find env(cv_name cv)=Some(CICtor cv(ctxNumParams ctx)nf).
Hypothesis caps_params:forall m,caps_nparams(InductiveBlocks.blockCapsAt p m recursive)=ctxNumParams ctx.
Theorem constructed:StoredCapabilitySyntax.Holds env datum.
Proof.
  intros m member;exists(nth m cvs InductiveBlocks.defaultCV),(InductiveBlocks.blockCapsAt p m recursive);split.
  - exact(member_lookup m member).
  - split.
    + exists(ctxSort ctx);split.
      * rewrite sort;unfold InductiveBlocks.blockCapsAt;
          destruct(InductiveBlocks.ms_ctors(nth m(InductiveBlocks.bs_members p)InductiveBlocks.defaultMember))as[|a[|b cs]];reflexivity.
      * split;[rewrite(member_levels m member);exact declared|exact level].
    + intro isK;destruct(StoredKLinks.block_caps p m recursive isK)as[one[prop[ctor rawRow]]].
      pose proof(row m member)as selected;rewrite rawRow in selected;split.
      * rewrite <-(row_count m[(ctor,0)]selected);reflexivity.
      * exists ctor;rewrite(constructor_name m[(ctor,0)]selected 0 ctor 0 eq_refl),(caps_params m).
        exact(constructor_lookup m[(ctor,0)]selected 0 ctor 0 eq_refl).
Qed.
End Construction.
End StoredBlockCapabilities.
Print Assumptions StoredBlockCapabilities.constructed.
