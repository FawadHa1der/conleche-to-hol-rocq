(** Updating ctxFind while preserving inductive declarations leaves the
    logical hole relation and root arities unchanged. No checker run is
    replayed and no semantic service is transported here. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax BlockPositivity NestedPosDeriv NestedContextReindex FlatPosMono HoleMono.
Unset Implicit Arguments.
Module SourceHoleFrameReindex.
Import BlockPositivity NestedPositivity.
Section Context.
Variables(ctx:NestCtx)(find:Name->option ConstantInfo).
Local Abbreviation next:=(NestedContextReindex.withFind ctx find).
Hypothesis inds:forall n,NestedContextReindex.indView(ctxFind ctx n)=NestedContextReindex.indView(find n).
Theorem root:RootOk ctx<->RootOk next.
Proof.
  unfold RootOk;split;intros[count[vars arities]];split;[exact count|split;[exact vars|]|exact count|split;[exact vars|]];
    intros m bound;[rewrite <-(NestedContextReindex.arity ctx find inds)|rewrite(NestedContextReindex.arity ctx find inds)];apply arities;exact bound.
Qed.
Context{V:Type}{ST:SetTheory V}.
Theorem frame:forall prog d(r:@HoleMonotonicity.FrameRel V),
  FlatPositivityMono.HoleFrame ctx prog d r<->FlatPositivityMono.HoleFrame next prog d r.
Proof.
  intros prog d r;unfold FlatPositivityMono.HoleFrame;split;intros[agree holes];split;try exact agree;
    intros i h found.
  - rewrite <-(NestedContextReindex.arity ctx find inds);apply holes;exact found.
  - rewrite(NestedContextReindex.arity ctx find inds);apply holes;exact found.
Qed.
End Context.
End SourceHoleFrameReindex.
Print Assumptions SourceHoleFrameReindex.frame.
