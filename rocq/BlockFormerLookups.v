(** Every former name restored into a recorded constructor has an actual
    inductive declaration in the pre-constructor environment. This follows
    from blockNestCtx's executed nestHoles run, and the same declarations
    remain available through the constructor batch's lookup extension. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockHoleFacts ResolvedReading.
Import ListNotations.
Unset Implicit Arguments.
Module BlockFormerLookups.
Import BlockInstallation BlockPositivity.
Theorem holes_find:forall ctx holes,nestHoles ctx=Some holes->forall name,In name(ctxNames ctx)->
  exists cv caps,ctxFind ctx name=Some(CIInd cv caps).
Proof.
  intros ctx holes hh name hin;apply In_nth_error in hin as[m hm].
  assert(hb:m<length(ctxNames ctx))by(apply nth_error_Some;rewrite hm;discriminate).
  unfold nestHoles in hh;destruct(BlockHoleFacts.optionMapM_nth _ _ _ _ _ hh)as[hlen hrows].
  assert(hseq:nth_error(seq 0(length(ctxNames ctx)))m=Some m).
  { rewrite nth_error_seq;assert(hl:(m <? length(ctxNames ctx))=true)by(apply Nat.ltb_lt;exact hb);rewrite hl;reflexivity. }
  destruct(hrows m m hseq)as[e[he hc]];rewrite(nth_error_nth _ _ NAnon hm)in hc.
  destruct(ctxFind ctx name)as[ci|]eqn:hi;try discriminate;destruct ci;try discriminate;eauto.
Qed.
Theorem context_find:forall p cvs find ctx holes,blockNestCtx p cvs find=ret(ctx,holes)->ctxFind ctx=find.
Proof.
  intros p cvs find ctx holes hb;unfold blockNestCtx in hb.
  apply bind_ok in hb as[cv[hcv hb]];apply bind_ok in hb as[[ps rest][ho hb]];apply bind_ok in hb as[hs[hh hb]];inversion hb;reflexivity.
Qed.
Theorem block_find:forall p cvs env ctx holes,blockNestCtx p cvs(Env_find env)=ret(ctx,holes)->forall name,In name(ctxNames ctx)->
  exists cv caps,Env_find env name=Some(CIInd cv caps).
Proof.
  intros p cvs env ctx holes hb name hn.
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ hb)as[_[_[_[_ hh]]]].
  destruct(holes_find ctx holes hh name hn)as[cv[caps hf]].
  rewrite(context_find _ _ _ _ _ hb)in hf;eauto.
Qed.
Theorem block_resolves:forall p cvs env ctx holes,blockNestCtx p cvs(Env_find env)=ret(ctx,holes)->forall name,In name(ctxNames ctx)->resolved env name=true.
Proof. intros p cvs env ctx holes hb name hn;destruct(block_find _ _ _ _ _ hb name hn)as[cv[caps hf]];unfold resolved;rewrite hf;reflexivity. Qed.
Theorem preserved_find:forall p cvs env ctx holes,blockNestCtx p cvs(Env_find env)=ret(ctx,holes)->forall env',ResolvedReading.LookupExt env env'->
  forall name,In name(ctxNames ctx)->exists cv caps,Env_find env name=Some(CIInd cv caps) /\ Env_find env' name=Some(CIInd cv caps).
Proof. intros p cvs env ctx holes hb env' he name hn;destruct(block_find _ _ _ _ _ hb name hn)as[cv[caps hf]];exists cv,caps;split;[exact hf|exact(he name _ hf)]. Qed.
End BlockFormerLookups.
Print Assumptions BlockFormerLookups.preserved_find.
