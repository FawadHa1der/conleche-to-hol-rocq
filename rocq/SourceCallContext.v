(** The lookup update preserves the exact field-call reading and the
    selected member/ancestor/container target. Only the executed inductive
    view and external container observations are needed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockPositivity BlockRecursor NestedContextReindex SourceFieldCallCore CallSubstitutionSyntax SourceCallLeafTarget.
Unset Implicit Arguments.
Module SourceCallContext.
Import BlockPositivity BlockRecursors.
Section Syntax.
Variables(ctx:NestCtx)(find:Name->option ConstantInfo).
Local Abbreviation next:=(NestedContextReindex.withFind ctx find).
Theorem substitution:forall prog fvs,
  CallSubstitutionSyntax.callSubst ctx prog fvs=CallSubstitutionSyntax.callSubst next prog fvs.
Proof.
  intros;unfold CallSubstitutionSyntax.callSubst;rewrite(NestedContextReindex.hole_image ctx find);reflexivity.
Qed.
Theorem result:forall{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C)env(model:EnvModel env)phi base xs
  prog i rp fvs fs sigma leaf ws,
  SourceFieldCallCore.Result C M H env model ctx phi base xs prog i rp fvs fs sigma leaf ws<->
  SourceFieldCallCore.Result C M H env model next phi base xs prog i rp fvs fs sigma leaf ws.
Proof. intros;unfold SourceFieldCallCore.Result;rewrite substitution;reflexivity. Qed.
Hypothesis inds:forall n,NestedContextReindex.indView(ctxFind ctx n)=NestedContextReindex.indView(find n).
Hypothesis containers:forall n,Name_mem n(ctxNames ctx)=false->nestContainer ctx n=nestContainer next n.
Theorem cases:forall ns owner caller p out c prog leaf sub us pre b,
  SourceCallLeafTarget.Cases ctx ns owner caller p out c prog leaf sub us pre b->
  SourceCallLeafTarget.Cases next ns owner caller p out c prog leaf sub us pre b.
Proof.
  intros ns owner caller p out c prog leaf sub us pre b cases.
  destruct cases as[member|[ancestor|container]].
  - left;exact member.
  - right;left;destruct ancestor as[v[ty[h[ownerEq[selected[head[arity rest]]]]]]].
    exists v,ty,h;split;[exact ownerEq|split;[exact selected|split;[exact head|split;[|exact rest]]]].
    rewrite <-(NestedContextReindex.arity ctx find inds);exact arity.
  - right;right;destruct container as[np[cs[ni[ty[positive[bounded[head[prefix[external[found[enough[total[free[scopes[inside[occurrence[key[inst rest]]]]]]]]]]]]]]]]]].
    exists np,cs,ni,ty;split;[exact positive|split;[exact bounded|split;[exact head|split;[exact prefix|]]]].
    split;[exact external|split;[rewrite <-containers by exact external;exact found|]].
    split;[exact enough|split;[exact total|split;[exact free|split;[exact scopes|]]]].
    split;[exact inside|split;[exact occurrence|split;[exact key|split;[|exact rest]]]].
    rewrite <-(NestedContextReindex.inst_type ctx find inds);exact inst.
Qed.
End Syntax.
End SourceCallContext.
Print Assumptions SourceCallContext.result.
Print Assumptions SourceCallContext.cases.
