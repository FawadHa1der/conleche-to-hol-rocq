(** Transport already established telescope readings between semantic
    environments. This does not replay or assume monotonicity of checker
    callbacks; only finite expression readings and pointwise frames move. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  OpenTyping HoleMono InductiveValueTransfer RecursiveHypothesis NormalTelescopeDomains ResolvedReading.
Import ListNotations.
Unset Implicit Arguments.
Module MinorTypeTransfer.
Import OpenTyping.
Section Transfer.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval cval':Name->(Name->nat)->V)(env env':Env)(phi phi':Name->nat).
Local Abbreviation reads:=(InductiveValueTransfer.FieldsEq C M H cval cval' env env' phi phi').
Local Abbreviation frameeq:=(@InductiveValueTransfer.FrameEq V).
Theorem piArgs:forall fs,reads fs->forall source target g h,frameeq source target->
  (forall xs,HoleMonotonicity.SpineFit cval env phi source fs xs->g xs=h xs)->
  RecursiveHypothesis.piArgs C M H cval env phi source fs g=
  RecursiveHypothesis.piArgs C M H cval' env' phi' target fs h.
Proof.
  induction fs;intros hr source target g h hf hleaf;[exact(hleaf[]I)|].
  cbn[RecursiveHypothesis.piArgs].
  pose proof(InductiveValueTransfer.readsEq_frame C M H cval cval' env env' phi phi' a(hr a(or_introl eq_refl))source target hf)as he.
  unfold ST in he;rewrite <-he;apply piV_congr;intros x hx.
  apply IHfs;[intros e hin;exact(hr e(or_intror hin))|apply InductiveValueTransfer.frameEq_push;exact hf|].
  intros xs hxs;apply(hleaf(x::xs));split;assumption.
Qed.
Theorem typedReads:forall fs gs,reads fs->reads gs->forall source target source' target',
  frameeq source source'->frameeq target target'->
  NormalTelescopeDomains.TypedReads cval env phi source target fs gs->
  NormalTelescopeDomains.TypedReads cval' env' phi' source' target' fs gs.
Proof.
  induction fs;intros[|g gs]hfs hgs source target source' target' hs ht hr;try contradiction;[exact I|].
  destruct hr as[he hr];split.
  - unfold ST;rewrite <-(InductiveValueTransfer.readsEq_frame C M H cval cval' env env' phi phi' g(hgs g(or_introl eq_refl))target target' ht),
      <-(InductiveValueTransfer.readsEq_frame C M H cval cval' env env' phi phi' a(hfs a(or_introl eq_refl))source source' hs);exact he.
  - intros x hx;eapply IHfs with(source:=push x source)(target:=push x target);try(apply InductiveValueTransfer.frameEq_push;assumption).
    + intros e hin;exact(hfs e(or_intror hin)).
    + intros e hin;exact(hgs e(or_intror hin)).
    + apply hr;unfold ST in hx|-*;rewrite(InductiveValueTransfer.readsEq_frame C M H cval cval' env env' phi phi' a(hfs a(or_introl eq_refl))source source' hs);exact hx.
Qed.
End Transfer.
End MinorTypeTransfer.
Print Assumptions MinorTypeTransfer.piArgs.
Print Assumptions MinorTypeTransfer.typedReads.
