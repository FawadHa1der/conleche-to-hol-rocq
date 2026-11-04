(** Recursive field paths follow from the source positivity walk and frame
    preservation alone. No uncontextualized semantic normalization service
    is required to recover the exact function-valued recursive telescope. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping FlatPosDeriv FlatPosMono
  FlatFieldTelescope SourceFrame SourceFramedReading ParameterContextBridge FlatFieldGaps.
Import ListNotations.
Unset Implicit Arguments.
Module SourceFieldPath.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivity FlatPositivityMono FlatFieldTelescope.
Section Path.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx).
Hypothesis normal_frame:forall d e nf,SourceFrame.Frame d e->opWhnf ops env d e=ret nf->SourceFrame.Frame d nf.
Theorem checked:forall dep kb e kind nf,FlatD ops env ctx [] dep kb e kind nf->SourceFrame.Frame dep e->
  forall t(ids:nat->list Expr),Targets kind t->
  (forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m))->
  t<length(ctxNames ctx) /\ exists ds leaf ty,Path ctx dep nf ds leaf /\
    Scoped(dep+length ds)leaf /\ getAppFn leaf=EFVar(ctxNumParams ctx+t)ty /\
    forallb(fun a=>negb(nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx 0)a))(getAppArgs leaf)=true /\
    length(getAppArgs leaf)=length(ids t).
Proof.
  intros dep kb e kind nf hd;induction hd;intros hs t ids hk harity.
  - destruct hk;discriminate.
  - pose proof(normal_frame dep e(EForall a b)hs H)as hpi.
    destruct(ParameterContextBridge.frame_pi_parts _ _ _ hpi)as[ha[hb[hbv hbl]]].
    pose proof(SourceFrame.frame_open dep a b ha hb hbv hbl)as hopen.
    destruct(IHhd hopen t ids hk harity)as[ht[ds[leaf[ty[hp[hscope[hhead[hguard hlen]]]]]]]].
    split;[exact ht|exists(a::ds),leaf,ty;split].
    + apply path_pi;[apply SourceFramedReading.scope;exact ha| |exact H1|exact hp].
      apply SourceFramedReading.scope;exact(FlatFieldGaps.flat_frame ops env ctx [] normal_frame _ _ _ _ _ hd hopen).
    + cbn[length];replace(dep+S(length ds))with(S dep+length ds)by lia;
        split;[exact hscope|split;[exact hhead|split;assumption]].
  - destruct(root_lookup ctx i h H2)as[name[hip[hn[hname hargs]]]].
    assert(ht:t=i-ctxNumParams ctx).
    { destruct(kb =? 0);destruct hk as[hk|hk];inversion hk;reflexivity. }
    subst t;split;[apply nth_error_Some;rewrite hn;discriminate|].
    exists[],w,ty;split;[constructor|split;[rewrite Nat.add_0_r;apply SourceFramedReading.scope;exact(normal_frame dep e w hs H)|]].
    split;[replace(ctxNumParams ctx+(i-ctxNumParams ctx))with i by lia;exact H1|split;[exact H3|]].
    specialize(harity _ _ hn);rewrite hname,hargs in H4;lia.
Qed.
End Path.
End SourceFieldPath.
Print Assumptions SourceFieldPath.checked.
