(** The original block-hole replacement map is valid in every actual
    recursor-prefix frame. Parameter equality and image safety come from
    blockNestCtx's canonical openers; former applications use the already
    installed named former readings in the checked model. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockParts BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping FlatPosMono HoleMono HoleFrame
  BlockHoleFacts BlockParameterValues PrefixParameterValues FormerReplacementReading
  FreeReplacementReading RestoredCtorReading RestoredTelescopeSyntax RestoredTelescopeReading RecordedFieldReading.
Import ListNotations.
Unset Implicit Arguments.
Module PrefixRestoration.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono RestoredTelescopeSyntax.
Lemma parameters_scoped:forall p cvs find ctx holes,blockNestCtx p cvs find=ret(ctx,holes)->
  forall e,In e(ctxParams ctx)->Scoped(ctxNumParams ctx)e.
Proof.
  intros p cvs find ctx holes hb e he;apply In_nth_error in he as[i hi].
  destruct(BlockParameterValues.blockNestCtx_params _ _ _ _ _ hb i e hi)as[ty ->].
  pose proof(proj1(proj2(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ hb)))))as hl.
  assert(i<length(ctxParams ctx))by(apply nth_error_Some;rewrite hi;discriminate).
  split;cbn[fvarRange bvarBound];lia.
Qed.
Section Frame.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)
  (p:InductiveBlocks.BlockShape)(cvs:list ConstantVal)(find:Name->option ConstantInfo)(ctx:NestCtx)(holes:list Expr).
Hypothesis context_run:blockNestCtx p cvs find=ret(ctx,holes).
Variables(u:nat->nat)(ids:nat->list Expr)(base:nat->V)(candidate:nat->V)(values:list V).
Local Abbreviation dep:=(length values).
Local Abbreviation ps:=(firstn(ctxNumParams ctx)values).
Local Abbreviation params:=(HoleMonotonicity.consList ps base).
Local Abbreviation target:=(HoleMonotonicity.consList values base).
Local Abbreviation source:=(MemberHoleFrames.frame C M H cval env phi(length(ctxNames ctx))u ids params candidate).
Hypothesis enough_params:ctxNumParams ctx<=length values.
Lemma params_length:length ps=ctxNumParams ctx.
Proof. rewrite length_firstn,Nat.min_l;[reflexivity|exact enough_params]. Qed.
Theorem parameters_read:map(fun a=>interp cval env phi target(readAt dep a))(ctxParams ctx)=ps.
Proof.
  pose proof(proj1(proj2(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)))))as hl.
  rewrite <-(FormerReplacementReading.map_seq_nth Expr(ctxParams ctx)(ESort LZero))at 1;rewrite map_map,hl.
  rewrite <-(FormerReplacementReading.map_seq_nth V ps(P.pt C M))at 1;rewrite params_length.
  apply map_ext_in;intros i hi;apply in_seq in hi.
  assert(hn:nth_error(ctxParams ctx)i=Some(nth i(ctxParams ctx)(ESort LZero)))by(apply nth_error_nth';lia).
  destruct(BlockParameterValues.blockNestCtx_params _ _ _ _ _ context_run i _ hn)as[ty he];rewrite he.
  cbn[readAt closeN interp];rewrite PrefixParameterValues.nth_firstn by lia.
  exact(BlockParameterValues.consList_nth V values base(P.pt C M)i ltac:(lia)).
Qed.
Theorem parameter_slots:forall i,i<ctxNumParams ctx->target(dep-1-i)=params(ctxNumParams ctx-1-i).
Proof.
  intros i hi;rewrite(BlockParameterValues.consList_nth V values base(P.pt C M)i ltac:(lia)).
  pose proof(BlockParameterValues.consList_nth V ps base(P.pt C M)i ltac:(rewrite params_length;exact hi))as hr.
  rewrite params_length in hr;rewrite hr.
  rewrite PrefixParameterValues.nth_firstn by exact hi;reflexivity.
Qed.
Theorem source_parameters:map(fun a=>interp cval env phi source(readAt(hiAt ctx 0)a))(ctxParams ctx)=ps.
Proof. exact(BlockParameterValues.actual_params C M H cval env phi p cvs find ctx holes context_run u ids base ps candidate params_length). Qed.
Hypothesis applications:FormerReplacementReading.FormerApplications cval env phi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)source.
Theorem former_values:forall m name,nth_error(ctxNames ctx)m=Some name->
  SpineModel.apps(interp cval env phi target(EConst name(map LParam(ctxLps ctx))))
    (map(fun a=>interp cval env phi target(readAt dep a))(ctxParams ctx))=
  MemberHoleFrames.holeVal C M H cval env phi u ids params candidate m.
Proof.
  intros m name hn;assert(hm:m<length(ctxNames ctx))by(apply nth_error_Some;rewrite hn;discriminate).
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)as[_[_[_[_ hh]]]].
  destruct(proj2(BlockHoleFacts.nestHoles_vars ctx holes hh)m hm)as[ty ht].
  pose proof(applications m name _ hn ht)as ha.
  rewrite source_parameters in ha;rewrite parameters_read.
  cbn[readAt closeN interp]in ha;change(SpineModel.apps(interp cval env phi target(EConst name(map LParam(ctxLps ctx))))ps=
    MemberHoleFrames.holeVal C M H cval env phi u ids params candidate m).
  replace(0+(hiAt ctx 0-1-(ctxNumParams ctx+m)))with(length(ctxNames ctx)-1-m)in ha by(unfold hiAt;lia).
  unfold ST in ha;rewrite(MemberHoleFrames.frame_hole C M H cval env phi(length(ctxNames ctx))u ids params candidate m hm)in ha.
  exact ha.
Qed.
Theorem images:
  RestoredTelescopeSyntax.ClosedImages(nestHoleImg ctx[]) /\
  RestoredTelescopeReading.SafeImages(hiAt ctx 0)dep(nestHoleImg ctx[]) /\
  FreeVariableReplacementReading.FreeImageLaw cval env phi(nestHoleImg ctx[])(hiAt ctx 0)dep source target.
Proof.
  split.
  - intros i e he;exact(RestoredCtorReading.hole_images_closed ctx
      (fun a ha=>proj2(parameters_scoped _ _ _ _ _ context_run a ha))i e he).
  - split.
    + exact(RecordedFieldReading.restoration_safe ctx dep enough_params(parameters_scoped _ _ _ _ _ context_run)).
    + apply RestoredCtorReading.image_law;[exact parameter_slots|exact former_values].
Qed.
End Frame.
End PrefixRestoration.
Print Assumptions PrefixRestoration.images.
