(** Recombine the exact root-member and nested-stack cases into the
    source HoleFrame relation consumed by full positivity monotonicity. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax BlockPositivity NestedPosDeriv SpineModel HoleMono FlatPosMono.
Import ListNotations.
Unset Implicit Arguments.
Module SourceHoleFrameCases.
Import BlockPositivity NestedPositivity.
Section Relation.
Context{V:Type}{ST:SetTheory V}.
Variables(ctx:NestCtx)(prog:list NestHole)(rel:@HoleMonotonicity.FrameRel V).
Hypothesis root:RootOk ctx.
Hypothesis arities:forall i h,nth_error(rev prog)i=Some h->length(keyArgs(holeKey h))<=nestArity ctx(keyName(holeKey h)).
Hypothesis agree:HoleMonotonicity.AgreesOff rel(HoleMonotonicity.closedHoles(hiAt ctx(length prog))(ctxNumParams ctx)(hiAt ctx(length prog))).
Hypothesis members:forall m,m<length(ctxNames ctx)->forall rho rho',rel rho rho'->forall is,
  length is=nth m(ctxNumIndices ctx)0->HoleMonotonicity.SubsetV
    (SpineModel.apps(rho(hiAt ctx(length prog)-1-(ctxNumParams ctx+m)))is)
    (SpineModel.apps(rho'(hiAt ctx(length prog)-1-(ctxNumParams ctx+m)))is).
Hypothesis nested:forall i h,nth_error(rev prog)i=Some h->forall rho rho',rel rho rho'->forall is,
  length is+length(keyArgs(holeKey h))=nestArity ctx(keyName(holeKey h))->HoleMonotonicity.SubsetV
    (SpineModel.apps(rho(hiAt ctx(length prog)-1-hiAt ctx i))is)
    (SpineModel.apps(rho'(hiAt ctx(length prog)-1-hiAt ctx i))is).
Theorem checked:FlatPositivityMono.HoleFrame ctx prog(hiAt ctx(length prog))rel.
Proof.
  split;[exact agree|intros j h found rho rho' related is size].
  unfold nestHoleAt in found;destruct(ctxNumParams ctx<=?j)eqn:low;[apply Nat.leb_le in low|discriminate].
  destruct(j-ctxNumParams ctx<?length(ctxNames ctx))eqn:part.
  - apply Nat.ltb_lt in part;rewrite nth_error_app1 in found by(unfold rootHoles;rewrite length_map;exact part).
    unfold rootHoles in found;rewrite nth_error_map in found.
    destruct(nth_error(ctxNames ctx)(j-ctxNumParams ctx))as[name|]eqn:entry;[|discriminate].
    inversion found;subst h;cbn[holeKey keyArgs keyName]in size.
    assert(name_eq:name=nth(j-ctxNumParams ctx)(ctxNames ctx)NAnon)by(symmetry;apply nth_error_nth;exact entry).
    rewrite name_eq,(proj2(proj2 root)_ part),(proj1 root)in size.
    replace j with(ctxNumParams ctx+(j-ctxNumParams ctx))by lia.
    apply(members _ part rho rho' related is);lia.
  - apply Nat.ltb_ge in part;rewrite nth_error_app2 in found by(unfold rootHoles;rewrite length_map;exact part).
    unfold rootHoles in found;rewrite length_map in found.
    pose proof(arities _ h found)as enough.
    replace j with(hiAt ctx(j-ctxNumParams ctx-length(ctxNames ctx)))by(unfold hiAt;lia).
    apply(nested _ h found rho rho' related is);lia.
Qed.
End Relation.
End SourceHoleFrameCases.
Print Assumptions SourceHoleFrameCases.checked.
