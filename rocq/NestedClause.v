(** SetModel/NestRec.lean: an indexed least-fixed-point clause at a
    parameter frame. This is a presentation of an already constructed
    operator, not a new primitive or a checker acceptance assumption.
    Its induction theorem is derived from the existing tuple LFP laws. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Tuple.
Unset Implicit Arguments.
Module NestedClause.
Record Clause (V F:Type):Type:={
  level:nat;
  width:nat;
  indices:nat->V;
  operator:F->(nat->V)->nat->V;
  fits:F->(nat->V)->V->nat->nat->list V->Prop;
  injection:nat->nat->list V->V
}.
Arguments level {V F} _.
Arguments width {V F} _.
Arguments indices {V F} _ _.
Arguments operator {V F} _ _ _ _.
Arguments fits {V F} _ _ _ _ _ _ _.
Arguments injection {V F} _ _ _ _.
Section Clause.
Context{V F:Type}(C:P.Ops V)(M:P.Meta V).
Variable cl:Clause V F.
Definition carrier(rho:F):nat->V:=
  Tuples.lfpTuple C M(level cl)(width cl)(indices cl)(operator cl rho).
Record OkAt(rho:F):Prop:={
  monotone:Tuples.MonoTuple C M(level cl)(width cl)(indices cl)(operator cl rho);
  maps:Tuples.MapsTuple C M(level cl)(width cl)(indices cl)(operator cl rho);
  closed:exists L,Tuples.IsClosedTuple C M(level cl)(width cl)(indices cl)(operator cl rho)L;
  fibre:forall X,Tuples.InTupleSpace C M(level cl)(width cl)(indices cl)X->
    forall c,c<width cl->forall t,P.mem C t(indices cl c)->forall x,
    P.mem C x(P.app C M(operator cl rho X c)t)<->
    exists j fs,fits cl rho X t c j fs /\ x=injection cl c j fs
}.
Context(H:P.Laws C).
Theorem carrier_mem:forall rho,Tuples.InTupleSpace C M(level cl)(width cl)(indices cl)(carrier rho).
Proof. intro rho;apply(Tuples.lfpTuple_mem C M H). Qed.
Theorem injection_mem:forall rho,OkAt rho->forall c,c<width cl->forall t,
  P.mem C t(indices cl c)->forall j fs,fits cl rho(carrier rho)t c j fs->
  P.mem C(injection cl c j fs)(P.app C M(carrier rho c)t).
Proof.
  intros rho h c hc t ht j fs hf;unfold carrier.
  apply(Tuples.lfpTuple_closed C M H _ _ _ _(closed rho h)(monotone rho h)(maps rho h)c hc t ht).
  apply(proj2(fibre rho h _ (carrier_mem rho)c hc t ht _));exists j,fs;auto.
Qed.
Theorem induction:forall rho,OkAt rho->forall Q:nat->V->V->Prop,
  (forall c,c<width cl->forall t,P.mem C t(indices cl c)->forall j fs,
    fits cl rho(Tuples.sepTuple C M(level cl)(width cl)(indices cl)(operator cl rho)Q)t c j fs->
    Q c t(injection cl c j fs))->
  forall c,c<width cl->forall t,P.mem C t(indices cl c)->forall x,
    P.mem C x(P.app C M(carrier rho c)t)->Q c t x.
Proof.
  intros rho h Q step;apply(Tuples.lfpTuple_induction C M H _ _ _ _
    (closed rho h)(monotone rho h)(maps rho h)Q).
  intros c hc t ht x hx.
  destruct(proj1(fibre rho h _ (Tuples.sepTuple_mem C M H _ _ _ _ Q)c hc t ht x)hx)
    as[j[fs[hfit ->]]];exact(step c hc t ht j fs hfit).
Qed.
End Clause.
End NestedClause.
Print Assumptions NestedClause.induction.
