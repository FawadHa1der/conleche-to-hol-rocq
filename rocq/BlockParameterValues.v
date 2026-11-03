(** The parameter expressions created by blockNestCtx evaluate to the
    actual parameter spine under the derived member-hole frame. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping HoleMono HoleFrame CtorReturn
  FormerReplacementReading BlockHoleFacts.
Import ListNotations.
Unset Implicit Arguments.
Module BlockParameterValues.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping.
Module HM:=HoleMonotonicity.
Module HF:=MemberHoleFrames.
Module CR:=ConstructorReturnReading.
Module FR:=FormerReplacementReading.
Module BH:=BlockHoleFacts.
Lemma consList_nth:forall V(xs:list V)rho default i,i<length xs ->
  HM.consList xs rho(length xs-1-i)=nth i xs default.
Proof.
  intros V xs;induction xs as[|x xs ih];intros rho default[|i]hi;simpl in hi|-*;try lia.
  - replace(length xs-0-0)with(length xs)by lia;rewrite CR.consList_high by lia;rewrite Nat.sub_diag;reflexivity.
  - replace(length xs-0-S i)with(length xs-1-i)by lia;apply ih;lia.
Qed.
Lemma blockNestCtx_params:forall p cvs find ctx holes,blockNestCtx p cvs find=ret(ctx,holes) ->
  forall i e,nth_error(ctxParams ctx)i=Some e ->exists ty,e=EFVar i ty.
Proof.
  intros p cvs find ctx holes hr;unfold blockNestCtx in hr.
  apply bind_ok in hr as[cv[hcv hr]];apply bind_ok in hr as[[ps tail][hp hr]];apply bind_ok in hr as[hs[hh hr]].
  inversion hr;subst;apply unwrap_ok in hp;intros i e he;destruct(proj2(openPisAtFvars_vars _ _ _ _ _ hp)i e he)as[ty ht];exists ty;exact ht.
Qed.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem actual_params:forall p cvs find ctx holes,blockNestCtx p cvs find=ret(ctx,holes) ->
  forall u ids base xs candidate,length xs=ctxNumParams ctx ->
  map(fun a=>interp cval env phi(HF.frame C M H cval env phi(length(ctxNames ctx))u ids(HM.consList xs base)candidate)(readAt(hiAt ctx 0)a))(ctxParams ctx)=xs.
Proof.
  intros p cvs find ctx holes hb u ids base xs candidate hxs.
  destruct(BH.blockNestCtx_shapes p cvs find ctx holes hb)as[h1[h2[h3[hlen hh]]]].
  rewrite <-(FR.map_seq_nth Expr(ctxParams ctx)(ESort LZero))at 1;rewrite map_map.
  transitivity(map(fun i=>nth i xs(P.pt C M))(seq 0(length xs)));[|apply FR.map_seq_nth].
  rewrite hlen,hxs;apply map_ext_in;intros i hi;apply in_seq in hi.
  assert(hnth:nth_error(ctxParams ctx)i=Some(nth i(ctxParams ctx)(ESort LZero)))by(apply nth_error_nth';lia).
  destruct(blockNestCtx_params p cvs find ctx holes hb i _ hnth)as[ty he];rewrite he;cbn[readAt closeN interp].
  rewrite HF.frame_param by(unfold hiAt;lia).
  replace(0+(hiAt ctx 0-1-i)-length(ctxNames ctx))with(length xs-1-i)by(unfold hiAt;lia).
  apply consList_nth;lia.
Qed.
End Reading.
End BlockParameterValues.
Print Assumptions BlockParameterValues.actual_params.
