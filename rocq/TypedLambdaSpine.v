(** A typed generated lambda and its actual domain fits give a fully
    graded application spine. This discharges the reduct grading required
    by persistent iota contracts, independently of the graph equation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockPositivity BlockRecursor OpenSyntaxFacts OpenTyping HoleMono HoleFrame FlatTeleAcc U4Slots GeneratedLambdaReading.
Import ListNotations.
Unset Implicit Arguments.
Module TypedLambdaSpine.
Import BlockPositivity BlockRecursors OpenSyntaxFacts OpenTyping.
Section Spines.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem lamNest:forall fs body rho xs,
  WellDenoted cval env phi rho(GeneratedLambdaReading.lamNest fs body)->
  HoleMonotonicity.SpineFit cval env phi rho fs xs->
  SpineModel.Slots(interp cval env phi rho(GeneratedLambdaReading.lamNest fs body))xs.
Proof.
  induction fs as[|f fs ih];intros body rho[|x xs]hw hf;try contradiction;[constructor|].
  cbn[GeneratedLambdaReading.lamNest WellDenoted]in hw;destruct hw as[hfwd[hfty[hb[B[hm hB]]]]];destruct hf as[hx hfit].
  cbn[GeneratedLambdaReading.lamNest interp].
  apply(@SpineModel.slots_cons_piV V ST _ x xs(interp cval env phi rho f)B).
  - apply lamV_mem;assumption.
  - exact hx.
  - exact hfty.
  - rewrite app_lamV by exact hx;apply ih;[apply hb;exact hx|exact hfit].
Qed.
Theorem closed_lambdas:forall fs body rhs,
  rhs=closeLams fs 0 body->hasFvar rhs=false->
  ConstructorU4Slots.FieldsScoped 0 fs->fvarRange body<=length fs->forall rho xs,
  WellDenoted cval env phi rho rhs->
  HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields 0 fs)xs->
  SpineModel.Slots(interp cval env phi rho rhs)xs.
Proof.
  intros fs body rhs he hc hs hb rho xs hw hf.
  assert(hsyntax:rhs=GeneratedLambdaReading.lamNest(FlatTelescopeAccessibility.readFields 0 fs)(readAt(length fs)body)).
  { pose proof(GeneratedLambdaReading.closeN_lams fs 0 body hs hb)as hr;rewrite <-he in hr;
      unfold readAt in hr at 1;rewrite closeN_of_no_fvar in hr by exact hc;exact hr. }
  rewrite hsyntax in hw|-*;exact(lamNest _ _ _ _ hw hf).
Qed.
End Spines.
End TypedLambdaSpine.
Print Assumptions TypedLambdaSpine.closed_lambdas.
