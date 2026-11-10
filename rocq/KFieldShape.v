(** The generated K capability identifies exactly one nullary retained
    constructor. This transfers the actual checker metadata to the LFP
    fields without assuming injectivity of proof constructors, nonrecursion
    of other members, or an independently supplied semantic decoder. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity FormerCheckFacts BlockHoleFacts
  ConstructorGroupFacts ConstructorBatchFacts CtorDataExtraction FieldWalkFacts FlatBlockAccess FlatTeleAcc StoredKLinks UnitlikeFieldShape.
Import ListNotations.
Unset Implicit Arguments.
Module KFieldShape.
Import BlockInstallation BlockPositivity.
Module B:=InductiveBlocks.
Module FB:=FlatBlockAccessibility.
Section Block.
Variables(ops:CheckerOps)(env0 env1:Env)(rawp p:B.BlockShape)(r:bool)(cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr)
  (ctors:list(list(ConstantVal*nat)))(outs:list(list(list NestFieldKind*Expr)))(dss:list(list FB.CtorDatum))(sorts:list(list(list Level))).
Hypothesis accepted:checkBlockInds ops env0 rawp r=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis groups_run:checkBlockCtors ops env1 env1 p(combine(B.bs_members p)cvs)=ret(ctors,sorts).
Hypothesis alignment:ConstructorDataExtraction.ListTriple
  (ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.DatumMatches ops env1 ctx holes))ctors outs dss.
Theorem fields:forall m,m<length(ctxNames ctx)->caps_ruleK(B.blockCapsAt p m r)=true->
  FB.fields ctx(fun q=>nth q dss[])m=[[]].
Proof.
  intros m hm hu;destruct(StoredKLinks.block_caps p m r hu)as[hk[hp[cv hc]]].
  destruct(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ accepted)as[hn[hmem rest]].
  pose proof(proj1(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run))as hnames.
  assert(hml:m<length(B.bs_members p))by(rewrite hnames in hm;unfold B.memberNames in hm;rewrite length_map in hm;exact hm).
  assert(hcvlen:length cvs=length(B.bs_members p)).
  { apply(f_equal(@length Name))in hn;unfold B.memberNames in hn;rewrite !length_map in hn;rewrite hmem;exact hn. }
  assert(hpair:nth_error(combine(B.bs_members p)cvs)m=Some(nth m(B.bs_members p)B.defaultMember,nth m cvs B.defaultCV)).
  { apply UnitlikeFieldShape.combine_at;apply nth_error_nth';[exact hml|rewrite hcvlen;exact hml]. }
  assert(hrow:nth_error ctors m=Some[(cv,0)]).
  { rewrite(proj1(ConstructorGroupFacts.checkBlockCtors_items _ _ _ _ _ _ _ groups_run)),nth_error_map,hpair;cbn[option_map fst];rewrite hc;reflexivity. }
  pose proof(ConstructorBatchFacts.group_matches _ _ _ _ _ _ _ alignment m[(cv,0)]hrow)as hmatch.
  unfold ConstructorBatchFacts.outputs,ConstructorBatchFacts.data in hmatch.
  inversion hmatch as[|ca out d cs os ds hd htail];subst;inversion htail;subst.
  destruct hd as[hchecked[hnf rest']];cbn[snd]in hnf.
  pose proof(proj2(proj2(ConstructorFieldWalk.fieldsD_lengths ops env1 ctx[]_ _ _ _ _ _ _(proj1 hchecked))))as hlen.
  rewrite hnf in hlen;apply length_zero_iff_nil in hlen.
  unfold FB.fields,FB.normalFields.
  rewrite <-H2;cbn[map];rewrite hlen;reflexivity.
Qed.
End Block.
End KFieldShape.
Print Assumptions KFieldShape.fields.
