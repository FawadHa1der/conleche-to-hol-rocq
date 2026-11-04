(** A member hole's stored annotation is the original former signature
    specialized at the actual parameter values. Every candidate family
    inhabits this annotation using the primitive-derived family space. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Tuple Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping FlatPosMono HoleMono HoleFrame
  CtorReturn ParameterReading DeclaredCrestReading ParameterSubstitutionTyping InductiveValues
  SourceFrame SourceVariableBindings SourceOpenBindings HoleBindingSyntax BlockParameterValues FormerReplacementReading BlockHoleFacts.
Import ListNotations.
Unset Implicit Arguments.
Module MemberHoleAnnotations.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono SourceFrame SourceVariableBindings SourceOpenBindings.
Module HM:=HoleMonotonicity.
Module HF:=MemberHoleFrames.
Theorem hole_entry:forall ctx holes,nestHoles ctx=Some holes->forall j x,nth_error holes j=Some x->
  exists cv info ty,j<length(ctxNames ctx) /\ctxFind ctx(nth j(ctxNames ctx)NAnon)=Some(CIInd cv info) /\
    instPisWith(ctxParams ctx)(cv_type cv)=Some ty /\x=EFVar(ctxNumParams ctx+j)ty.
Proof.
  intros ctx holes hr j x hx;unfold nestHoles in hr;destruct(BlockHoleFacts.optionMapM_nth _ _ _ _ _ hr)as[hl hi];rewrite length_seq in hl.
  assert(hj:j<length(ctxNames ctx))by(rewrite <-hl;apply nth_error_Some;rewrite hx;discriminate).
  assert(hseq:nth_error(seq 0(length(ctxNames ctx)))j=Some j).
  { rewrite nth_error_seq;assert(hb:(j <? length(ctxNames ctx))=true)by(apply Nat.ltb_lt;exact hj);rewrite hb;reflexivity. }
  destruct(hi j j hseq)as[y[hy hf]];rewrite hx in hy;inversion hy;subst y.
  destruct(ctxFind ctx(nth j(ctxNames ctx)NAnon))as[ci|]eqn:hfind;try discriminate;
    destruct ci as[cv|cv value hint|cv|cv info|cv np nf|cv mi rp rules];try discriminate.
  destruct(instPisWith(ctxParams ctx)(cv_type cv))as[ty|]eqn:ht;try discriminate;inversion hf;subst x.
  exists cv,info,ty;repeat split;assumption||reflexivity.
Qed.
Section Values.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem parameter_values:forall vars,Bound vars->forall xs base,length xs=length vars->
  map(fun a=>interp cval env phi(HM.consList xs base)(readAt(length vars)a))vars=xs.
Proof.
  intros vars hb xs base hl;rewrite <-(FormerReplacementReading.map_seq_nth Expr vars(ESort LZero))at 1;rewrite map_map.
  transitivity(map(fun i=>nth i xs pt)(seq 0(length xs)));[|apply FormerReplacementReading.map_seq_nth].
  rewrite hl;apply map_ext_in;intros i hi;apply in_seq in hi.
  assert(hn:nth_error vars i=Some(nth i vars(ESort LZero)))by(apply nth_error_nth';lia).
  destruct(hb i _ hn)as[ty[he rest]];rewrite he;cbn[readAt closeN interp].
  replace(0+(length vars-1-i))with(length xs-1-i)by lia;apply BlockParameterValues.consList_nth;lia.
Qed.
Theorem annotation:forall vars cty ty pds ids s,
  Bound vars->fvarRange cty=0->bvarBound cty=0->
  InductiveBlocks.stripPis(length vars)cty=Some(pds,InductiveBlocks.mkPis ids(ESort s))->
  instPisWith vars cty=Some ty->forall base xs,length xs=length vars->
  WellDenoted cval env phi base cty->IsTy(interp cval env phi base cty)->HM.SpineFit cval env phi base pds xs->
  TypeAt cval env phi(HM.consList xs base)(length vars)ty /\
  interp cval env phi(HM.consList xs base)(readAt(length vars)ty)=
    interp cval env phi(HM.consList xs base)(InductiveBlocks.mkPis ids(ESort s)).
Proof.
  intros vars cty ty pds ids s hb hf hbound hstrip hinst base xs hx hw ht hfit.
  assert(hargs:forall a,In a vars->Scoped(length vars)a).
  { intros a ha;pose proof(HoleBindingSyntax.frame_member vars hb a ha)as[hs[hb' hl]];split;[apply wscoped_range;exact hs|exact hb']. }
  assert(hwd:forall a,In a vars->WellDenoted cval env phi(HM.consList xs base)(readAt(length vars)a)).
  { intros a ha;apply In_nth_error in ha as[i hi];destruct(hb i a hi)as[t[-> rest]];exact I. }
  pose proof(parameter_values vars hb xs base hx)as hvalues;split.
  - apply(ParameterSubstitutionTyping.specialized_type cval env phi vars cty ty pds _ (length vars)hargs hf hbound hstrip hinst base _ hw ht hwd).
    rewrite hvalues;exact hfit.
  - rewrite(ParameterTelescopeReading.instPisWith_read cval env phi vars cty ty pds _ (length vars)hargs ltac:(lia)hbound hstrip hinst),hvalues.
    destruct(ParameterTelescopeReading.stripPis_bounds(length vars)cty pds(InductiveBlocks.mkPis ids(ESort s))hstrip 0 0 ltac:(lia)ltac:(lia))as[hfree hbb].
    rewrite DeclaredConstructorReading.closeN_no_free by lia.
    apply(DeclaredConstructorReading.interp_range_ext cval env phi (InductiveBlocks.mkPis ids(ESort s)) (length vars)ltac:(lia));intros i hi.
    apply ConstructorReturnReading.consList_low;lia.
Qed.
End Values.
Section Families.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem candidate:forall vars cty ty pds ids s,
  Bound vars->fvarRange cty=0->bvarBound cty=0->
  InductiveBlocks.stripPis(length vars)cty=Some(pds,InductiveBlocks.mkPis ids(ESort s))->
  instPisWith vars cty=Some ty->forall base xs,length xs=length vars->
  WellDenoted cval env phi base cty->IsTy(interp cval env phi base cty)->HM.SpineFit cval env phi base pds xs->
  forall w k u indices x j,Level_eval phi s=w->j<k->indices j=ids->
  Tuples.InTupleSpace C M w k(HF.indices C M H cval env phi u indices(HM.consList xs base))x->
  TypeAt cval env phi(HM.consList xs base)(length vars)ty /\
  HF.holeVal C M H cval env phi u indices(HM.consList xs base)x j ∈ˢ interp cval env phi(HM.consList xs base)(readAt(length vars)ty).
Proof.
  intros vars cty ty pds ids s hb hf hbound hstrip hinst base xs hx hw ht hfit w k u indices x j hs hj hids hspace.
  destruct(annotation cval env phi vars cty ty pds ids s hb hf hbound hstrip hinst base xs hx hw ht hfit)as[hty he].
  split;[exact hty|rewrite he].
  pose proof(InductiveValues.formerValue_mem C M H cval env phi w k u indices(HM.consList xs base)x hspace j hj)as hm.
  rewrite hids in hm.
  unfold ST in *.
  rewrite <-(InductiveValues.piFields_interp C M H cval env phi ids(HM.consList xs base)(ESort s)).
  cbn[interp];rewrite hs;exact hm.
Qed.
End Families.
End MemberHoleAnnotations.
Print Assumptions MemberHoleAnnotations.candidate.
