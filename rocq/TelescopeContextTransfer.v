(** Equality of fitted parameter spines transports satisfied source
    contexts. Reconstructing the spine from the context and reading it
    back is pointwise, with no functional-extensionality requirement. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts HoleMono SatisfiedSpine FittedContext.
Import ListNotations.
Unset Implicit Arguments.
Module TelescopeContextTransfer.
Section Context.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem forward:forall fs gs n T tail,
  InductiveBlocks.stripPis n T=Some(gs,tail)->
  (forall rho,WellDenoted cval env phi rho T)->
  (forall rho xs,HoleMonotonicity.SpineFit cval env phi rho fs xs->
    HoleMonotonicity.SpineFit cval env phi rho gs xs)->
  forall rho,Sat cval env phi(rev fs)rho->Sat cval env phi(rev gs)rho.
Proof.
  intros fs gs n T tail hstrip htype hfit rho hs.
  destruct(SatisfiedSpine.telescope cval env phi fs rho hs)as[xs[base[hxs[hlen he]]]].
  pose proof(FittedContext.closed cval env phi n T gs tail hstrip base xs(htype base)(hfit base xs hxs))as ht.
  rewrite(Sat_ext cval env phi(rev gs)he)in ht;exact ht.
Qed.
Theorem equivalent:forall fs gs n T A tail leaf,
  InductiveBlocks.stripPis n T=Some(fs,tail)->InductiveBlocks.stripPis n A=Some(gs,leaf)->
  (forall rho,WellDenoted cval env phi rho T)->(forall rho,WellDenoted cval env phi rho A)->
  (forall rho xs,HoleMonotonicity.SpineFit cval env phi rho fs xs<->
    HoleMonotonicity.SpineFit cval env phi rho gs xs)->
  forall rho,Sat cval env phi(rev fs)rho<->Sat cval env phi(rev gs)rho.
Proof.
  intros fs gs n T A tail leaf ht ha hwt hwa hf rho;split.
  - apply(forward fs gs n A leaf ha hwa);intros r xs hh;apply(hf r xs);exact hh.
  - apply(forward gs fs n T tail ht hwt);intros r xs hh;apply(hf r xs);exact hh.
Qed.
End Context.
End TelescopeContextTransfer.
Print Assumptions TelescopeContextTransfer.equivalent.
