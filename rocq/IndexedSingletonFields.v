(** The singleton large-elimination field condition includes fields
    recovered from constructor indices, as well as propositional fields.
    Equal interpreted index argument lists therefore determine the complete
    constructor field list. No injectivity of squashed payloads is used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics HoleMono BlockParameterValues.
Import ListNotations.
Unset Implicit Arguments.
Module IndexedSingletonFields.
Lemma maps_agree:forall(A D:Type)(f g:A->D)xs,map f xs=map g xs->forall x,In x xs->f x=g x.
Proof.
  intros A D f g xs;induction xs;intros he x hi;[contradiction|].
  inversion he as[[hh ht]];destruct hi as[<-|hi];[exact hh|exact(IHxs ht x hi)].
Qed.
Lemma lists_equal:forall(A:Type)(xs ys:list A)d,length xs=length ys->
  (forall i,i<length xs->nth i xs d=nth i ys d)->xs=ys.
Proof.
  intros A xs;induction xs as[|x xs ih];intros[|y ys]d hl he;cbn[length]in hl;try discriminate;[reflexivity|].
  f_equal;[exact(he 0 ltac:(cbn[length];lia))|apply(ih ys d);[lia|]].
  intros i hi;exact(he(S i)ltac:(cbn[length];lia)).
Qed.
Section Fields.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Lemma fit_length:forall fs xs rho,HoleMonotonicity.SpineFit cval env phi rho fs xs->length xs=length fs.
Proof.
  induction fs;intros[|x xs]rho hf;cbn[HoleMonotonicity.SpineFit]in hf;try contradiction;[reflexivity|].
  destruct hf as[hx ht];cbn[length];f_equal;exact(IHfs xs(push x rho)ht).
Qed.
Lemma field_mem:forall fs xs rho,HoleMonotonicity.SpineFit cval env phi rho fs xs->forall i,i<length fs->
  nth i xs(P.pt C M) ∈ˢ interp cval env phi(HoleMonotonicity.consList(firstn i xs)rho)(nth i fs(ESort LZero)).
Proof.
  induction fs;intros[|x xs]rho hf i hi;cbn[HoleMonotonicity.SpineFit]in hf;try contradiction;try(cbn[length]in hi;lia).
  destruct hf as[hx ht];destruct i;[exact hx|].
  change(nth i xs(P.pt C M) ∈ˢ interp cval env phi(HoleMonotonicity.consList(firstn i xs)(push x rho))(nth i fs(ESort LZero))).
  apply IHfs;[exact ht|cbn[length]in hi;lia].
Qed.
Definition Determines rho fs results:=forall i,i<length fs->
  (forall xs,HoleMonotonicity.SpineFit cval env phi rho fs xs->
    interp cval env phi(HoleMonotonicity.consList(firstn i xs)rho)(nth i fs(ESort LZero)) ∈ˢ P.prop C M) \/
  In(EBVar(length fs-1-i))results.
Theorem unique:forall rho fs results,Determines rho fs results->forall xs ys,
  HoleMonotonicity.SpineFit cval env phi rho fs xs->HoleMonotonicity.SpineFit cval env phi rho fs ys->
  map(interp cval env phi(HoleMonotonicity.consList xs rho))results=
    map(interp cval env phi(HoleMonotonicity.consList ys rho))results->xs=ys.
Proof.
  intros rho fs results hd xs ys hx hy he.
  pose proof(fit_length fs xs rho hx)as hlx;pose proof(fit_length fs ys rho hy)as hly.
  apply(lists_equal V xs ys(P.pt C M));[lia|intros i hi].
  assert(hif:i<length fs)by lia;destruct(hd i hif)as[hp|hin].
  - pose proof(field_mem fs xs rho hx i hif)as hmx;pose proof(field_mem fs ys rho hy i hif)as hmy.
    assert(hex:nth i xs(P.pt C M)=P.pt C M)by(exact(proj1(P.mem_prop M H _)(hp xs hx)_ hmx)).
    assert(hey:nth i ys(P.pt C M)=P.pt C M)by(exact(proj1(P.mem_prop M H _)(hp ys hy)_ hmy));congruence.
  - pose proof(maps_agree Expr V _ _ results he(EBVar(length fs-1-i))hin)as hread.
    cbn[interp]in hread.
    rewrite <-hlx in hread at 1;rewrite <-hly in hread at 1.
    rewrite(BlockParameterValues.consList_nth V xs rho(P.pt C M)i hi),
      (BlockParameterValues.consList_nth V ys rho(P.pt C M)i ltac:(lia))in hread;exact hread.
Qed.
End Fields.
End IndexedSingletonFields.
Print Assumptions IndexedSingletonFields.unique.
