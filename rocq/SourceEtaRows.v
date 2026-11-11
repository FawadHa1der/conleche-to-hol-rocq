(** Every new eta-capable former names its actual checked singleton,
    nonindexed constructor row. No semantic reconstruction law is assumed. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity FormerCheckFacts FormerLookupFacts
  BlockHoleFacts AcceptedBlockMetadata ConstructorGroupFacts UnitlikeFieldShape SourceStructureRows.
Import ListNotations.
Unset Implicit Arguments.
Module SourceEtaRows.
Import BlockInstallation BlockPositivity.
Lemma caps:forall p m rec,caps_eta(InductiveBlocks.blockCapsAt p m rec)=true->exists cv nf,
  InductiveBlocks.ms_ctors(nth m(InductiveBlocks.bs_members p)InductiveBlocks.defaultMember)=[(cv,nf)] /\
  InductiveBlocks.ms_nIdx(nth m(InductiveBlocks.bs_members p)InductiveBlocks.defaultMember)=0 /\
  caps_etaCtor(InductiveBlocks.blockCapsAt p m rec)=cv_name cv /\
  caps_etaParams(InductiveBlocks.blockCapsAt p m rec)=InductiveBlocks.bs_nP p /\
  caps_etaFields(InductiveBlocks.blockCapsAt p m rec)=nf.
Proof.
  intros p m rec;unfold InductiveBlocks.blockCapsAt;
    destruct(InductiveBlocks.ms_ctors(nth m(InductiveBlocks.bs_members p)InductiveBlocks.defaultMember))as[|[cv nf][|other cs]]eqn:hc;
    cbn[caps_eta caps_etaCtor caps_etaParams caps_etaFields fst snd];intro he;try discriminate.
  apply andb_true_iff in he as[he hr];apply andb_true_iff in he as[hi hp];apply Nat.eqb_eq in hi.
  exists cv,nf;repeat split;assumption.
Qed.
Section Rows.
Variables(ops:CheckerOps)(env0 env1:Env)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)
  (cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr)(ctors:list(list(ConstantVal*nat)))(sortss:list(list(list Level))).
Hypothesis block_run:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Hypothesis groups:checkBlockCtors ops env1 env1 p(combine(InductiveBlocks.bs_members p)cvs)=ret(ctors,sortss).
Lemma row:forall m,m<length cvs->forall ctor nf,
  InductiveBlocks.ms_ctors(nth m(InductiveBlocks.bs_members p)InductiveBlocks.defaultMember)=[(ctor,nf)]->
  nth_error ctors m=Some[(ctor,nf)].
Proof.
  intros m hm ctor nf hc;destruct(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ block_run)as[hn[hmem more]].
  assert(hlen:length cvs=length(InductiveBlocks.bs_members p)).
  { apply(f_equal(@length Name))in hn;unfold InductiveBlocks.memberNames in hn;rewrite !length_map in hn;rewrite hmem;exact hn. }
  assert(hpair:nth_error(combine(InductiveBlocks.bs_members p)cvs)m=
    Some(nth m(InductiveBlocks.bs_members p)InductiveBlocks.defaultMember,nth m cvs InductiveBlocks.defaultCV)).
  { apply UnitlikeFieldShape.combine_at;apply nth_error_nth';lia. }
  rewrite(proj1(ConstructorGroupFacts.checkBlockCtors_items _ _ _ _ _ _ _ groups)),nth_error_map,hpair;
    cbn[option_map fst];rewrite hc;reflexivity.
Qed.
Theorem member:forall name former cap,
  Env_find env1 name=Some(CIInd former cap)->In name(ctxNames ctx)->caps_eta cap=true->
  exists m ms ctor nf sorts,
    nth_error(ctxNames ctx)m=Some name /\ nth_error cvs m=Some former /\
    nth_error(InductiveBlocks.bs_members p)m=Some ms /\ InductiveBlocks.ms_nIdx ms=0 /\
    nth_error ctors m=Some[(ctor,nf)] /\
    FormerCheckFacts.indices(ctxNumParams ctx)former=[] /\
    caps_etaCtor cap=cv_name ctor /\ caps_etaParams cap=ctxNumParams ctx /\ caps_etaFields cap=nf /\
    checkSumCtor ops env1 env1 name(ctxLps ctx)(ctxNumParams ctx)0(ctxSort ctx)
      (InductiveBlocks.bs_isProp p)(InductiveBlocks.bs_large p)ctor nf former=ret(ctor,sorts).
Proof.
  intros name former cap hf hin heta.
  pose proof(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ block_run context_run)as hnames.
  rewrite <-hnames in hin;apply in_map_iff in hin as[cv[hname hin]];subst name;apply In_nth_error in hin as[m hm].
  pose proof(AcceptedBlockMetadata.former_lookup ops env0 env1 rawp p isRec cvs ctx holes block_run context_run unique m cv hm)as hlookup.
  rewrite hf in hlookup;inversion hlookup;subst cv cap.
  destruct(caps p m isRec heta)as[ctor[nf[hrow[hzero[hctor[hparams hfields]]]]]].
  assert(hmBound:m<length cvs)by(apply nth_error_Some;rewrite hm;discriminate).
  pose proof(row m hmBound ctor nf hrow)as hcs.
  assert(hmember:nth_error(InductiveBlocks.bs_members p)m=
    Some(nth m(InductiveBlocks.bs_members p)InductiveBlocks.defaultMember)).
  { apply nth_error_nth';destruct(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ block_run)as[hn[hmem more]].
    apply(f_equal(@length Name))in hn;unfold InductiveBlocks.memberNames in hn;rewrite !length_map in hn;rewrite hmem;lia. }
  pose proof(SourceStructureRows.indices_empty ops env0 env1 rawp p isRec cvs ctx holes block_run context_run
    m _ former hmember hm hzero)as hidx.
  assert(hname:nth_error(ctxNames ctx)m=Some(cv_name former))by(rewrite <-hnames,nth_error_map,hm;reflexivity).
  pose proof(AcceptedBlockMetadata.constructor_runs ops env0 env1 rawp p isRec cvs ctx holes block_run context_run
    (fun r=>FormerCheckFacts.indices(ctxNumParams ctx)(nth r cvs InductiveBlocks.defaultCV))
    ltac:(intros r c hc;cbn beta;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV hc);reflexivity)
    ctors sortss groups m[(ctor,nf)]hcs)as hr.
  cbn beta in hr;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV hm),hidx in hr;cbn[length]in hr.
  rewrite(nth_error_nth _ _ NAnon hname)in hr.
  destruct(proj2(ConstructorGroupFacts.checkSumCtors_items _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr)0 ctor nf eq_refl)
    as[sorts[hs hcheck]].
  exists m,(nth m(InductiveBlocks.bs_members p)InductiveBlocks.defaultMember),ctor,nf,sorts.
  repeat split;try assumption.
  rewrite hparams;exact(eq_sym(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run))))).
Qed.
End Rows.
End SourceEtaRows.
Print Assumptions SourceEtaRows.member.
