(** Trace a newly installed structure table to the exact member index,
    single constructor check and empty checked index telescope. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockTail
  FormerCheckFacts BlockHoleFacts ConstructorGroupFacts AcceptedBlockMetadata SourceTableEntries.
Import ListNotations BlockInstallation BlockPositivity UniformBlockInstall.
Unset Implicit Arguments.
Module SourceStructureRows.
Module B:=InductiveBlocks.
Theorem entry:forall ops env p cvs ctors sortss,
  checkBlockCtors ops env env p(combine(B.bs_members p)cvs)=ret(ctors,sortss)->forall name i e,
  SourceTableEntries.EntryOf p(combine(B.bs_members p)(combine ctors sortss))name i e->
  exists m ms cv nf sorts former,
    nth_error(B.bs_members p)m=Some ms /\nth_error cvs m=Some former /\
    nth_error ctors m=Some[(cv,nf)] /\nth_error sortss m=Some[sorts] /\B.ms_nIdx ms=0 /\
    checkSumCtor ops env env(cv_name(B.ms_cvT ms))(B.blockLps p)(B.bs_nP p)0(B.bs_resSort p)
      (B.bs_isProp p)(B.bs_large p)cv nf former=ret(cv,sorts) /\
    SourceTableEntries.Generated(cv_name(B.ms_cvT ms))(cv_name cv)(B.blockLps p)(B.bs_nP p)nf(B.bs_resSort p)
      (structProjGuards(cv_type cv)(B.bs_nP p)nf sorts)cv name i e.
Proof.
  intros ops env p cvs ctors sortss hg name i e[ms[cv[nf[sorts[hin[hz generated]]]]]].
  apply In_nth_error in hin as[m hm].
  destruct(AcceptedBlockMetadata.combine_nth_inv _ _ _ _ _ _ _ hm)as[hms hpair].
  destruct(AcceptedBlockMetadata.combine_nth_inv _ _ _ _ _ _ _ hpair)as[hcs hss].
  destruct(ConstructorGroupFacts.checkBlockCtors_items _ _ _ _ _ _ _ hg)as[hmap hrows].
  pose proof hcs as hread;rewrite hmap,nth_error_map in hread.
  destruct(nth_error(combine(B.bs_members p)cvs)m)as[[ms' former]|]eqn:hrow;[|discriminate].
  inversion hread as[hctors].
  destruct(AcceptedBlockMetadata.combine_nth_inv _ _ _ _ _ _ _ hrow)as[hms' hcv].
  rewrite hms in hms';inversion hms';subst ms'.
  destruct(hrows m ms former hrow)as[rows[hrows_lookup hr]].
  rewrite hss in hrows_lookup;inversion hrows_lookup;subst rows.
  cbn[fst]in hctors;rewrite hctors in hr.
  destruct(proj2(ConstructorGroupFacts.checkSumCtors_items _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr)0 cv nf eq_refl)
    as[us[hu hctor]].
  cbn[nth_error]in hu;inversion hu;subst us;rewrite hz in hctor.
  exists m,ms,cv,nf,sorts,former;exact(conj hms(conj hcv(conj hcs(conj hss(conj hz(conj hctor generated)))))).
Qed.
Theorem indices_empty:forall ops env0 env1 rawp p isRec cvs ctx holes,
  checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p))->
  blockNestCtx p cvs(Env_find env1)=ret(ctx,holes)->forall m ms cv,
  nth_error(B.bs_members p)m=Some ms->nth_error cvs m=Some cv->B.ms_nIdx ms=0->
  FormerCheckFacts.indices(ctxNumParams ctx)cv=[].
Proof.
  intros ops env0 env1 rawp p isRec cvs ctx holes hb hc m ms cv hms hcv hz.
  destruct(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ hb)as[h1[hmem[hp hitems]]].
  destruct(hitems m cv hcv)as[ms'[hms'[ht more]]].
  rewrite hmem,hms' in hms;inversion hms;subst ms'.
  apply length_zero_iff_nil.
  rewrite(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ hc)))),hp,
    (proj1(proj2(FormerCheckFacts.checkBlockTele_telescope _ _ _ _ _ _ ht)));exact hz.
Qed.
End SourceStructureRows.
Print Assumptions SourceStructureRows.entry.
Print Assumptions SourceStructureRows.indices_empty.
