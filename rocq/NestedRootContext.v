(** The root arities and canonical parameter coordinates used by the full
    positivity derivation are consequences of actual former checking and
    blockNestCtx. They are not an extra semantic block invariant. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity OpenSyntaxFacts
  FormerCheckFacts FormerLookupFacts BlockHoleFacts NestedPosDeriv.
Import ListNotations.
Unset Implicit Arguments.
Module NestedRootContext.
Import BlockInstallation BlockPositivity.
Lemma parameters:forall p cvs find ctx holes,blockNestCtx p cvs find=ret(ctx,holes)->
  length(ctxParams ctx)=ctxNumParams ctx /\forall x,In x(ctxParams ctx)->
    exists i ty,x=EFVar i ty /\i<ctxNumParams ctx.
Proof.
  intros p cvs find ctx holes run;unfold blockNestCtx in run.
  apply bind_ok in run as[cv[head run]];apply bind_ok in run as[[ps tail][opened run]];apply unwrap_ok in opened.
  apply bind_ok in run as[hs[hole_run run]];inversion run;subst ctx holes;cbn[ctxParams ctxNumParams fst snd].
  destruct(OpenSyntaxFacts.openPisAtFvars_vars _ _ _ _ _ opened)as[count coordinates].
  split;[exact count|intros x member;apply In_nth_error in member as[i hi]].
  destruct(coordinates i x hi)as[ty equal];exists i,ty;split;[cbn in equal;exact equal|].
  assert(i<length ps)by(apply nth_error_Some;rewrite hi;discriminate);lia.
Qed.
Lemma index_counts:forall p cvs find ctx holes,blockNestCtx p cvs find=ret(ctx,holes)->
  ctxNumIndices ctx=InductiveBlocks.nIdxs p.
Proof.
  intros p cvs find ctx holes run;unfold blockNestCtx in run.
  apply bind_ok in run as[cv[head run]];apply bind_ok in run as[[ps tail][opened run]];
    apply bind_ok in run as[hs[hole_run run]];inversion run;reflexivity.
Qed.
Theorem checked:forall ops env rawp isRec env1 cvs p ctx holes,
  checkBlockInds ops env rawp isRec=ret(env1,(cvs,p))->
  blockNestCtx p cvs(Env_find env1)=ret(ctx,holes)->NoDup(ctxNames ctx)->NestedPositivity.RootOk ctx.
Proof.
  intros ops env rawp isRec env1 cvs p ctx holes checked context unique.
  destruct(parameters _ _ _ _ _ context)as[count coordinates];split;[exact count|split;[exact coordinates|]].
  pose proof(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ checked context)as names.
  destruct(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ checked)as[raw_names[members[params items]]].
  intros m hm;assert(bound:m<length cvs)by(rewrite <-names,length_map in hm;exact hm).
  pose proof(nth_error_nth' cvs InductiveBlocks.defaultCV bound)as cv_at.
  set(cv:=nth m cvs InductiveBlocks.defaultCV)in *.
  assert(name:cv_name cv=nth m(ctxNames ctx)NAnon).
  { assert(nth_error(ctxNames ctx)m=Some(cv_name cv))by(rewrite <-names,nth_error_map,cv_at;reflexivity).
    symmetry;exact(nth_error_nth _ _ _ H). }
  pose proof(FormerLookupFacts.lookup cvs p isRec 0 env ltac:(rewrite names;exact unique)m cv cv_at)as found.
  destruct(FormerCheckFacts.checkBlockInds_runs _ _ _ _ _ _ _ checked)as[ms[rest[first[s[qs[hmembers[hfirst[hrest[hagree[hcvs[hp henv]]]]]]]]]]].
  rewrite <-henv,name in found.
  unfold nestArity;rewrite(FormerLookupFacts.context_find _ _ _ _ _ context),found.
  destruct(items m cv cv_at)as[member[member_at[tele sort]]].
  destruct(checkBlockTele_shape _ _ _ _ _ _ tele)as[hn[hl[valid[ds strip]]]].
  destruct(InductiveBlocks.stripPis_rebuild _ _ _ _ strip)as[lengths rebuilt].
  rewrite <-rebuilt,FormerCheckFacts.piBinders_mkPis_sort;cbn[fst].
  rewrite(index_counts _ _ _ _ _ context).
  assert(idx:nth m(InductiveBlocks.nIdxs p)0=InductiveBlocks.ms_nIdx member).
  { apply nth_error_nth;unfold InductiveBlocks.nIdxs;rewrite members,nth_error_map,member_at;reflexivity. }
  rewrite idx,lengths.
  rewrite(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context)))),params;reflexivity.
Qed.
End NestedRootContext.
Print Assumptions NestedRootContext.checked.
