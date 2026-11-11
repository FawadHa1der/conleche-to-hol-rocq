(** Comparable nested frames permit arbitrary tuples on each side. Only
    non-hole positions agree; no tuple order is smuggled into accessibility.
    Actual admissible positions and point exclusion are preserved by the
    frame extension. StoredGroupValues supplies the new positive fibres. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Arith.Compare_dec micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  SpineModel BlockPositivity HoleMono HoleAcc FlatPosAcc FlatPosMono
  NestedHoleRelation NestedHolePositions.
Import ListNotations.
Unset Implicit Arguments.
Module NestedAccessibilityRelation.
Import BlockPositivity.
Section Relations.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Definition extend(r:@HoleMonotonicity.FrameRel V)
  (allowed:(nat->V)->(nat->V)->list V->list V->Prop):@HoleMonotonicity.FrameRel V:=
  fun s s'=>exists rho rho' small large,r rho rho'/\allowed rho rho' small large /\
    s=HoleMonotonicity.consList small rho/\s'=HoleMonotonicity.consList large rho'.
Variables(ctx:NestCtx)(prog news:list NestHole)(r:@HoleMonotonicity.FrameRel V)
  (allowed:(nat->V)->(nat->V)->list V->list V->Prop).
Hypothesis lengths:forall rho rho' small large,allowed rho rho' small large->
  length small=length news /\length large=length news.
Hypothesis agree:HoleMonotonicity.AgreesOff r
  (HoleMonotonicity.closedHoles(hiAt ctx(length prog))(ctxNumParams ctx)(hiAt ctx(length prog))).
Theorem agrees:HoleMonotonicity.AgreesOff(extend r allowed)
  (HoleMonotonicity.closedHoles(hiAt ctx(length prog)+length news)(ctxNumParams ctx)(hiAt ctx(length(rev news++prog)))).
Proof.
  intros s s'[rho[rho'[small[large[rel[allow[-> ->]]]]]]]i outside.
  destruct(lengths rho rho' small large allow)as[ls ll].
  assert(high:length news<=i).
  { destruct(le_dec(length news)i);[assumption|exfalso;apply outside].
    unfold HoleMonotonicity.closedHoles,hiAt;rewrite length_app,length_rev;lia. }
  rewrite!NestedHoleRelation.cons_after by lia;rewrite ls,ll.
  apply(agree rho rho' rel(i-length news));intro inside;apply outside.
  unfold HoleMonotonicity.closedHoles,hiAt in *;rewrite length_app,length_rev;lia.
Qed.
Theorem frame:FlatPositivityAcc.AccHoleFrame ctx(rev news++prog)(hiAt ctx(length prog)+length news)
  (NestedHolePositions.Q ctx(rev news++prog)(hiAt ctx(length prog)+length news))(extend r allowed).
Proof.
  split;[exact agrees|intros i key found].
  exists i,key;split;[exact found|].
  pose proof(FlatPositivityMono.nestHoleAt_bounds ctx(rev news++prog)i key found)as[lo hi].
  unfold hiAt in hi;rewrite length_app,length_rev in hi;unfold hiAt;repeat split;try reflexivity;lia.
Qed.
Hypothesis inherited:HoleAccessibility.PtFreeOn C M H
  (NestedHolePositions.Q ctx prog(hiAt ctx(length prog)))r.
Hypothesis fresh:forall rho rho' small large,r rho rho'->allowed rho rho' small large->
  forall p key,nth_error news p=Some key->forall xs,length xs=NestedHolePositions.arity ctx key->
  ~P.mem C(P.pt C M)(SpineModel.apps(nth p small(P.pt C M))xs).
Theorem point_free:HoleAccessibility.PtFreeOn C M H
  (NestedHolePositions.Q ctx(rev news++prog)(hiAt ctx(length prog)+length news))(extend r allowed).
Proof.
  intros s s0[rho[rho'[small[large[rel[allow[-> ->]]]]]]]i xs admissible member.
  destruct(lengths rho rho' small large allow)as[ls ll].
  apply NestedHolePositions.append in admissible as[[p[key[found[pos count]]]]|[high old]].
  - assert(bound:p<length news)by(apply nth_error_Some;rewrite found;discriminate).
    assert(selected:nth_error small p=Some(nth p small(P.pt C M)))by(apply nth_error_nth';lia).
    rewrite pos,<-ls,(NestedHoleRelation.cons_low small rho p _ selected)in member.
    exact(fresh rho rho' small large rel allow p key found xs count member).
  - rewrite NestedHoleRelation.cons_after in member by lia;rewrite ls in member.
    exact(inherited rho rho' rel(i-length news)xs old member).
Qed.
End Relations.
End NestedAccessibilityRelation.
Print Assumptions NestedAccessibilityRelation.frame.
Print Assumptions NestedAccessibilityRelation.point_free.
