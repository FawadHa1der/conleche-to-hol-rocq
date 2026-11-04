(** Every family candidate satisfies the actual source member-hole
    context. Stored former annotations are specialized using their raw
    parameter spines, and candidate membership is derived from family
    space membership. No candidate-context or crest-grading conclusion is
    required from the caller. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Tuple Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping FlatPosMono HoleMono HoleFrame
  CtorReturn FlatConstructorInstall SourceFrame SourceContext SourceConstants SourceVariableBindings
  SourceOpenBindings HoleBindingSyntax SourceHoleSatisfaction MemberHoleAnnotations BlockHoleFacts BlockParameterValues.
Import ListNotations.
Unset Implicit Arguments.
Module MemberHoleContext.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono SourceFrame SourceVariableBindings SourceOpenBindings.
Module HM:=HoleMonotonicity.
Module HF:=MemberHoleFrames.
Section Contexts.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Definition holeValues k u ids params candidate:=map(HF.holeVal C M H cval env phi u ids params candidate)(seq 0 k).
Lemma holeValues_length:forall k u ids params candidate,length(holeValues k u ids params candidate)=k.
Proof. intros;unfold holeValues;rewrite length_map,length_seq;reflexivity. Qed.
Lemma holeValues_nth:forall k u ids params candidate j,j<k->
  nth j(holeValues k u ids params candidate)pt=HF.holeVal C M H cval env phi u ids params candidate j.
Proof.
  intros k u ids params candidate j hj;apply nth_error_nth.
  unfold holeValues;rewrite nth_error_map,nth_error_seq.
  assert(hb:(j <? k)=true)by(apply Nat.ltb_lt;exact hj);rewrite hb;reflexivity.
Qed.
Lemma frame_values:forall k u ids params candidate i,
  HF.frame C M H cval env phi k u ids params candidate i=
  HM.consList(holeValues k u ids params candidate)params i.
Proof.
  intros k u ids params candidate i;destruct(Nat.lt_ge_cases i k)as[hi|hi].
  - unfold HF.frame;assert(hl:(i <? k)=true)by(apply Nat.ltb_lt;exact hi);rewrite hl.
    pose proof(BlockParameterValues.consList_nth V(holeValues k u ids params candidate)params pt(k-1-i)
      ltac:(rewrite holeValues_length;lia))as he.
    rewrite holeValues_length in he;replace(k-1-(k-1-i))with i in he by lia;rewrite he,holeValues_nth by lia;reflexivity.
  - rewrite HF.frame_param by exact hi;rewrite ConstructorReturnReading.consList_high,holeValues_length by(rewrite holeValues_length;exact hi);reflexivity.
Qed.
Theorem satisfied:forall ctx holes w u ids base pvalues,
  length(ctxParams ctx)=ctxNumParams ctx->Bound(ctxParams ctx)->nestHoles ctx=Some holes->
  length pvalues=ctxNumParams ctx->Sat cval env phi(ContextOf(ctxParams ctx))(HM.consList pvalues base)->
  (forall j cv info,j<length(ctxNames ctx)->ctxFind ctx(nth j(ctxNames ctx)NAnon)=Some(CIInd cv info)->
    exists pds s,InductiveBlocks.stripPis(ctxNumParams ctx)(cv_type cv)=Some(pds,InductiveBlocks.mkPis(ids j)(ESort s)) /\
    Level_eval phi s=w /\hasFvar(cv_type cv)=false /\bvarBound(cv_type cv)=0 /\
    WellDenoted cval env phi base(cv_type cv) /\IsTy(interp cval env phi base(cv_type cv)) /\HM.SpineFit cval env phi base pds pvalues)->
  forall candidate,Tuples.InTupleSpace C M w(length(ctxNames ctx))
    (HF.indices C M H cval env phi u ids(HM.consList pvalues base))candidate->
  Sat cval env phi(ContextOf(ctxParams ctx++holes))
    (HF.frame C M H cval env phi(length(ctxNames ctx))u ids(HM.consList pvalues base)candidate).
Proof.
  intros ctx holes w u ids base pvalues hnp hb hh hp hs hformer candidate hcandidate.
  rewrite(Sat_ext cval env phi _ (frame_values _ u ids _ candidate)).
  apply SourceHoleSatisfaction.append.
  - rewrite holeValues_length;exact(eq_sym(proj1(BlockHoleFacts.nestHoles_vars _ _ hh))).
  - exact hs.
  - intros j h hj;destruct(MemberHoleAnnotations.hole_entry ctx holes hh j h hj)as[cv[info[ty[hj'[hlookup[hinst he]]]]]].
    destruct(hformer j cv info hj' hlookup)as[pds[s[hstrip[hsort[hfree[hbound[hw[ht hfit]]]]]]]].
    assert(hframe:Frame(length(ctxParams ctx))ty).
    { apply(proj1(HoleBindingSyntax.specialize(ctxParams ctx)(cv_type cv)ty(ctxParams ctx)
        ltac:(intros a ha;split;[apply HoleBindingSyntax.frame_member|apply SourceOpenBindings.self];assumption)
        (SourceConstants.closed_frame _ _ hfree hbound)(HoleBindingSyntax.known_closed _ _ hfree)hinst)). }
    destruct(MemberHoleAnnotations.candidate C M H cval env phi(ctxParams ctx)(cv_type cv)ty pds(ids j)s hb
      (FlatConstructorInstallation.hasFvar_range _ hfree)hbound ltac:(rewrite hnp;exact hstrip)hinst base pvalues ltac:(lia)hw ht hfit
      w(length(ctxNames ctx))u ids candidate j hsort hj' eq_refl hcandidate)as[hty hm].
    exists ty;split;[rewrite hnp;exact he|split;[exact hframe|split;[exact hty|]]].
    rewrite holeValues_nth by exact hj';exact hm.
Qed.
End Contexts.
End MemberHoleContext.
Print Assumptions MemberHoleContext.satisfied.
