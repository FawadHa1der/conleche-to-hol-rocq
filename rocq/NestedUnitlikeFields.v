(** The actual unitlike capability pins exactly one zero-field
    constructor. Accepted row/data alignment transfers that fact to the
    recorded LFP operator, rather than assuming a singleton semantic kit. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity FormerCheckFacts BlockHoleFacts
  ConstructorGroupFacts NestedRootData NestedDataRows NestedPosDeriv
  SourceNestedBlockAccessibility FlatTeleAcc UnitlikeFieldShape.
Import ListNotations.
Unset Implicit Arguments.
Module NestedUnitlikeFields.
Import BlockInstallation BlockPositivity.
Module B:=InductiveBlocks.
Section Block.
Variables(ops:CheckerOps)(env0 env1:Env)(rawp p:B.BlockShape)(r:bool)(cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr)
  (ctors:list(list(ConstantVal*nat)))(dss:list(list NestedRootData.Datum))(sorts:list(list(list Level))).
Hypothesis accepted:checkBlockInds ops env0 rawp r=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis groups_run:checkBlockCtors ops env1 env1 p(combine(B.bs_members p)cvs)=ret(ctors,sorts).
Hypothesis alignment:Forall2(Forall2(NestedRootData.Matches ops env1 ctx holes))ctors dss.
Theorem fields:forall m,m<length(ctxNames ctx)->caps_unitlike(B.blockCapsAt p m r)=true->
  SourceNestedBlockAccessibility.fields ctx(fun q=>nth q dss[])m=[[]].
Proof.
  intros m hm hu;destruct(UnitlikeFieldShape.caps p m r hu)as[hr[cv hc]].
  destruct(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ accepted)as[hn[hmem rest]].
  pose proof(proj1(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run))as hnames.
  assert(hml:m<length(B.bs_members p))by(rewrite hnames in hm;unfold B.memberNames in hm;rewrite length_map in hm;exact hm).
  assert(hcvlen:length cvs=length(B.bs_members p)).
  { apply(f_equal(@length Name))in hn;unfold B.memberNames in hn;rewrite !length_map in hn;rewrite hmem;exact hn. }
  assert(hpair:nth_error(combine(B.bs_members p)cvs)m=Some(nth m(B.bs_members p)B.defaultMember,nth m cvs B.defaultCV)).
  { apply UnitlikeFieldShape.combine_at;apply nth_error_nth';[exact hml|rewrite hcvlen;exact hml]. }
  assert(hrow:nth_error ctors m=Some[(cv,0)]).
  { rewrite(proj1(ConstructorGroupFacts.checkBlockCtors_items _ _ _ _ _ _ _ groups_run)),nth_error_map,hpair;cbn[option_map fst];rewrite hc;reflexivity. }
  destruct(NestedDataRows.forward _ _ _ _ _ alignment m[(cv,0)]hrow)as[row[selected matching]].
  inversion matching as[|ca d cs ds matched tail];subst;inversion tail;subst.
  destruct matched as[source[count[unique[crest[ty[sv[trees[infer[sort[deriv checks]]]]]]]]]];cbn[snd]in count.
  rewrite count in deriv;inversion deriv;subst.
  unfold SourceNestedBlockAccessibility.fields.
  rewrite(nth_error_nth _ _ [] selected);cbn[map].
  match goal with h:[]=NestedRootData.fields d|-_=>rewrite <-h end;reflexivity.
Qed.
End Block.
End NestedUnitlikeFields.
Print Assumptions NestedUnitlikeFields.fields.
