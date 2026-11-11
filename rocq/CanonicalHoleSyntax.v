(** Specializing a closed former with the real annotated parameter
    variables or with canonical placeholders yields the same closed
    hole annotation. This identifies the actual member-hole context. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecCheck
  OpenTyping SourceOpenBindings ClassFieldFacts.
Import ListNotations.
Unset Implicit Arguments.
Module CanonicalHoleSyntax.
Import BlockInstallation BlockPositivity GeneratedRecursorCheck OpenTyping.
Lemma erased_instantiate:forall e a k,
  eraseFVarTys(instantiate1 e a k)=instantiate1(eraseFVarTys e)(eraseFVarTys a)k.
Proof.
  induction e;intros a k;unfold eraseFVarTys in *;cbn[replaceFVars instantiate1];try reflexivity.
  - destruct(n =? k);[reflexivity|destruct(k <? n);reflexivity].
  - rewrite IHe1,IHe2;reflexivity.
  - rewrite IHe1,IHe2;reflexivity.
  - rewrite IHe1,IHe2;reflexivity.
  - rewrite IHe1,IHe2,IHe3;reflexivity.
  - rewrite IHe;reflexivity.
Qed.
Lemma erased_specialize:forall args e,
  option_map eraseFVarTys(instPisWith args e)=instPisWith(map eraseFVarTys args)(eraseFVarTys e).
Proof.
  induction args as[|a args ih];intro e;[reflexivity|].
  destruct e;cbn[instPisWith map];try reflexivity.
  change(option_map eraseFVarTys(instPisWith args(instantiate1 e2 a 0))=
    instPisWith(map eraseFVarTys args)(instantiate1(eraseFVarTys e2)(eraseFVarTys a)0)).
  rewrite <-erased_instantiate;apply ih.
Qed.
Lemma erased_closed:forall e,hasFvar e=false->eraseFVarTys e=e.
Proof.
  induction e;intro closed;unfold eraseFVarTys in *;cbn[replaceFVars];try reflexivity;try discriminate.
  - apply orb_false_iff in closed as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in closed as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in closed as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in closed as[hab hc];apply orb_false_iff in hab as[ha hb];rewrite IHe1,IHe2,IHe3 by assumption;reflexivity.
  - rewrite IHe by exact closed;reflexivity.
Qed.
Lemma list_ext:forall X(xs ys:list X),(forall i,nth_error xs i=nth_error ys i)->xs=ys.
Proof.
  intros X xs;induction xs;intros[|y ys]same;try reflexivity;try(specialize(same 0);discriminate).
  f_equal;[specialize(same 0);cbn in same;congruence|apply IHxs;intro i;exact(same(S i))].
Qed.
Theorem parameters:forall vars,SourceOpenBindings.Bound vars->map eraseFVarTys vars=nestPhs(length vars).
Proof.
  intros vars bound;apply list_ext;intro i;rewrite nth_error_map.
  unfold nestPhs;rewrite nth_error_map,nth_error_seq.
  destruct(nth_error vars i)as[x|]eqn:item.
  - assert(inside:(i <? length vars)=true)by(apply Nat.ltb_lt;apply nth_error_Some;rewrite item;discriminate).
    rewrite inside;destruct(bound i x item)as[ty[-> rest]];reflexivity.
  - assert(outside:(i <? length vars)=false)by(apply Nat.ltb_ge;apply nth_error_None;exact item).
    rewrite outside;reflexivity.
Qed.
Theorem specialized:forall vars cty ty,SourceOpenBindings.Bound vars->hasFvar cty=false->
  instPisWith vars cty=Some ty->
  instPisWith(nestPhs(length vars))cty=Some(eraseFVarTys ty) /\
    forall d,readAt d(eraseFVarTys ty)=readAt d ty.
Proof.
  intros vars cty ty bound closed run;split.
  - pose proof(erased_specialize vars cty)as equal;rewrite run,parameters,erased_closed in equal by assumption;exact(eq_sym equal).
  - intro d;apply ClassFieldFacts.erased_close.
Qed.
End CanonicalHoleSyntax.
Print Assumptions CanonicalHoleSyntax.specialized.
