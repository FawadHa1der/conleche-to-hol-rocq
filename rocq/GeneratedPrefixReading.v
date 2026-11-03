(** The prefix expressions in a generated recursive call evaluate to the
    original prefix argument values, after any constructor and IH fields.
    Selected motive/minor variables therefore use the prefix values whose
    actual generated types were established in the companion modules. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall BlockPositivity
  BlockRecursor OpenTyping HoleMono CtorReturn BlockParameterValues FormerReplacementReading GeneratedLambdaReading.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedPrefixReading.
Import BlockInstallation BlockPositivity BlockRecursors OpenTyping.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem fvar_value:forall values fields rho i ty,i<length values->
  interp cval env phi(HoleMonotonicity.consList fields(HoleMonotonicity.consList values rho))
    (readAt(length values+length fields)(EFVar i ty))=nth i values(P.pt C M).
Proof.
  intros values fields rho i ty hi;cbn[readAt closeN interp];rewrite ConstructorReturnReading.consList_high by lia.
  replace(0+(length values+length fields-1-i)-length fields)with(length values-1-i)by lia;apply BlockParameterValues.consList_nth;exact hi.
Qed.
Theorem slot_value:forall g s values fields rho,genNumParams g+s<length values->
  interp cval env phi(HoleMonotonicity.consList fields(HoleMonotonicity.consList values rho))
    (readAt(length values+length fields)(slotVar g s))=nth(genNumParams g+s)values(P.pt C M).
Proof. intros;apply fvar_value;assumption. Qed.
Theorem motive_value:forall g c s,motiveSlot(mkClassRead(genSlots g)[])c=Some s->forall values fields rho,
  genNumParams g+s<length values->
  interp cval env phi(HoleMonotonicity.consList fields(HoleMonotonicity.consList values rho))
    (readAt(length values+length fields)(motVar g c))=nth(genNumParams g+s)values(P.pt C M).
Proof. intros g c s hs values fields rho hi;unfold motVar;rewrite hs;apply slot_value;exact hi. Qed.
Theorem prefix_values:forall g rp,length(genParams g)=genNumParams g->
  (forall i e,nth_error(genParams g)i=Some e->exists ty,e=EFVar i ty)->forall values fields rho,
  length values=rp->
  map(fun e=>interp cval env phi(HoleMonotonicity.consList fields(HoleMonotonicity.consList values rho))
    (readAt(rp+length fields)e))(GeneratedLambdaReading.prefixVars g rp)=values.
Proof.
  intros g rp hlen hparams values fields rho hv;unfold GeneratedLambdaReading.prefixVars;rewrite map_map.
  transitivity(map(fun i=>nth i values(P.pt C M))(seq 0 rp));[|rewrite <-hv;apply FormerReplacementReading.map_seq_nth].
  apply map_ext_in;intros i hi;apply in_seq in hi.
  destruct(i <? genNumParams g)eqn:hp.
  - apply Nat.ltb_lt in hp.
    assert(hn:nth_error(genParams g)i=Some(nth i(genParams g)defaultExpr))by(apply nth_error_nth';lia).
    destruct(hparams i _ hn)as[ty he];rewrite he,<-hv;apply fvar_value;lia.
  - apply Nat.ltb_ge in hp;unfold slotVar;replace(genNumParams g+(i-genNumParams g))with i by lia;
      rewrite <-hv;apply fvar_value;lia.
Qed.
End Reading.
End GeneratedPrefixReading.
Print Assumptions GeneratedPrefixReading.prefix_values.
