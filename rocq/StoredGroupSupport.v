(** Source group-hole supports decoded to the old-hole/tuple sum used by
    joint LFP accessibility. Invalid full-arity index applications are
    discarded only after N2 proves that their values cannot change.
    The coordinate map follows actual group name order, not member order. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  Family Tuple Access AccessParamGroup TupleTower BlockPositivity NestedPosDeriv
  HoleMono HoleAcc SpineModel NestedHoleRelation NestedHolePositions StoredLfpDatum StoredFormerSyntax
  StoredContainerGroup StoredGroupCoordinates StoredGroupValues StoredGroupArity StoredHoleSupport TelescopeAgreement.
Import ListNotations.
Unset Implicit Arguments.
Module StoredGroupSupport.
Import BlockPositivity.
Section Support.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(ctx:NestCtx)(cval:Name->(Name->nat)->V)(datum:StoredLfpDatum.Data V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Variables(prog:list NestHole)(us:list Level)(ds:list Expr)(grp:list(Name*Expr))(psi:Name->nat)
  (parameters:(nat->V)->nat->V).
Hypothesis names:length(StoredLfpDatum.names datum)=StoredLfpDatum.members datum.
Hypothesis group:StoredContainerGroup.Facts ctx datum(hiAt ctx(length prog))us ds grp.
Hypothesis count:length ds=length(StoredLfpDatum.params datum psi).
Local Abbreviation news:=(NestedPositivity.grpNews us ds(hiAt ctx(length prog))grp).
Local Abbreviation oldQ:=(NestedHolePositions.Q ctx prog(hiAt ctx(length prog))).
Local Abbreviation newQ:=(NestedHolePositions.Q ctx(rev news++prog)(hiAt ctx(length prog)+length grp)).
Definition row i:=nth(length grp-1-i)grp(NAnon,ESort LZero).
Definition coordinate i:=StoredGroupCoordinates.index datum(fst(row i)).
Definition frame rho X:=HoleMonotonicity.consList(StoredGroupValues.values C M H datum psi grp(parameters rho)X)rho.
Definition Fits rho(o:@HoleAccessibility.Occ V):=HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)
  (StoredLfpDatum.frozenEnv datum)psi(parameters rho)(StoredLfpDatum.indexFields datum(coordinate(fst o))psi)(fst(snd o)).
Definition Retain rho(o:@HoleAccessibility.Occ V):=length grp<=fst o\/Fits rho o.
Definition decode(o:@HoleAccessibility.Occ V):HoleAccessibility.Occ+(nat*(V*V)):=
  if fst o<?length grp then inr(coordinate(fst o),(TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum(coordinate(fst o))psi)(fst(snd o)),snd(snd o)))
  else inl(fst o-length grp,snd o).
Definition held rho(o:@HoleAccessibility.Occ V):=HoleAccessibility.Adm oldQ o/\HoleAccessibility.Holds C M H rho o.
Definition Item rho X(o:@HoleAccessibility.Occ V):=ParameterGroupAccessibility.ItemIn C M(StoredLfpDatum.width datum)
  (fun m=>m<StoredLfpDatum.members datum)held(StoredLfpDatum.indices C M H datum psi(parameters rho))rho X(decode o).
Lemma row_found:forall i,i<length grp->nth_error grp(length grp-1-i)=Some(row i).
Proof. intros i bound;apply nth_error_nth';lia. Qed.
Lemma coordinate_bound:forall i,i<length grp->coordinate i<StoredLfpDatum.members datum.
Proof.
  intros i bound;exact(proj1(proj2(StoredGroupCoordinates.selected V ctx datum _ _ _ _ names group
    _ _(row_found i bound)))).
Qed.
Lemma fresh_value:forall rho X i,i<length grp->frame rho X i=
  StoredLfpDatum.holeValue C M H datum psi(parameters rho)X(coordinate i).
Proof.
  intros rho X i bound;pose proof(StoredGroupValues.position C M H datum psi grp(parameters rho)X rho
    (length grp-1-i)(row i)(row_found i bound))as value.
  replace(length grp-1-(length grp-1-i))with i in value by lia;exact value.
Qed.
Lemma old_value:forall rho X i,length grp<=i->frame rho X i=rho(i-length grp).
Proof.
  intros rho X i bound;unfold frame;rewrite NestedHoleRelation.cons_after by(rewrite StoredGroupValues.length_values;exact bound).
  rewrite StoredGroupValues.length_values;reflexivity.
Qed.
Lemma old_admissible:forall i n,newQ i n->length grp<=i->oldQ(i-length grp)n.
Proof.
  intros i n admissible old.
  assert(size:length news=length grp)by(unfold NestedPositivity.grpNews;apply length_map).
  rewrite <-size in admissible,old|-*.
  apply NestedHolePositions.append in admissible as[[j[key[found[pos arity]]]]|[bound output]];[|exact output].
  assert(j<length news)by(apply nth_error_Some;rewrite found;discriminate);lia.
Qed.
Lemma fresh_arity:forall i n,newQ i n->i<length grp->n=length(StoredLfpDatum.indexFields datum(coordinate i)psi).
Proof.
  intros i n admissible fresh.
  assert(size:length news=length grp)by(unfold NestedPositivity.grpNews;apply length_map).
  rewrite <-size in admissible.
  apply NestedHolePositions.append in admissible as[[j[key[found[pos arity]]]]|[bound old]];[|lia].
  unfold NestedPositivity.grpNews in found;rewrite nth_error_map in found.
  destruct(nth_error grp j)as[p|]eqn:selected;[inversion found;subst key|discriminate].
  assert(j<length grp)by(apply nth_error_Some;rewrite selected;discriminate).
  assert(index:j=length grp-1-i)by lia.
  assert(row_equal:row i=p)by(unfold row;rewrite <-index;exact(nth_error_nth _ _ _ selected)).
  unfold coordinate;rewrite row_equal.
  change(n=nestArity ctx(fst p)-length ds)in arity;rewrite arity.
  exact(StoredGroupArity.group C M H env ctx cval datum clause syntax lookup _ _ _ _ names group psi count p(nth_error_In grp j selected)).
Qed.
Theorem forward:forall rho X o,HoleAccessibility.Adm newQ o->Retain rho o->
  HoleAccessibility.Holds C M H(frame rho X)o->Item rho X o.
Proof.
  intros rho X[i[xs y]]admissible retained occurs;unfold Item,decode;cbn[fst snd].
  destruct(i<?length grp)eqn:inside.
  - apply Nat.ltb_lt in inside;assert(bound:coordinate i<StoredLfpDatum.members datum)by(apply coordinate_bound;exact inside).
    change(P.mem C y(SpineModel.apps(frame rho X i)xs))in occurs;rewrite fresh_value in occurs by exact inside.
    change(coordinate i<StoredLfpDatum.members datum/\Accessibility.InTup C M(StoredLfpDatum.width datum)
      (StoredLfpDatum.indices C M H datum psi(parameters rho))X
      (coordinate i,(TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum(coordinate i)psi)xs,y))).
    split;[exact bound|].
    apply(proj1(StoredHoleSupport.fitting C M H datum psi(parameters rho)X(coordinate i)xs
      ltac:(pose proof(StoredLfpDatum.members_first C M H datum cval clause);lia)ltac:(destruct retained as[old|fit];[cbn in old;lia|exact fit])y));exact occurs.
  - apply Nat.ltb_ge in inside;change(oldQ(i-length grp)(length xs)/\P.mem C y(SpineModel.apps(rho(i-length grp))xs)).
    split;[exact(old_admissible i(length xs)admissible inside)|].
    change(P.mem C y(SpineModel.apps(frame rho X i)xs))in occurs;rewrite old_value in occurs by exact inside;exact occurs.
Qed.
Theorem backward:forall rho X o,HoleAccessibility.Adm newQ o->Retain rho o->
  Item rho X o->HoleAccessibility.Holds C M H(frame rho X)o.
Proof.
  intros rho X[i[xs y]]admissible retained item;unfold Item,decode in item;cbn[fst snd]in item.
  change(P.mem C y(SpineModel.apps(frame rho X i)xs)).
  destruct(i<?length grp)eqn:inside.
  - apply Nat.ltb_lt in inside;rewrite fresh_value by exact inside.
    apply(proj2(StoredHoleSupport.fitting C M H datum psi(parameters rho)X(coordinate i)xs
      ltac:(pose proof(coordinate_bound i inside);pose proof(StoredLfpDatum.members_first C M H datum cval clause);lia)
      ltac:(destruct retained as[old|fit];[cbn in old;lia|exact fit])y));exact(proj2 item).
  - apply Nat.ltb_ge in inside;rewrite old_value by exact inside;exact(proj2 item).
Qed.
Theorem discarded:forall rho rho' X Y o,
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum psi(parameters rho))X->
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum psi(parameters rho'))Y->
  (forall m,m<StoredLfpDatum.members datum->TelescopeAgreement.Equal C M H(StoredLfpDatum.frozenValues datum)
    (StoredLfpDatum.frozenEnv datum)psi(parameters rho)(parameters rho')(StoredLfpDatum.indexFields datum m psi))->
  HoleAccessibility.Adm newQ o->~Retain rho o->
  HoleAccessibility.Holds C M H(frame rho X)o->HoleAccessibility.Holds C M H(frame rho' Y)o.
Proof.
  intros rho rho' X Y[i[xs y]]typed typed' domains admissible discarded occurs.
  assert(inside:i<length grp)by(destruct(Nat.lt_ge_cases i(length grp));[assumption|exfalso;apply discarded;left;exact H0]).
  assert(nofit:~Fits rho(i,(xs,y)))by(intro fit;apply discarded;right;exact fit).
  change(P.mem C y(SpineModel.apps(frame rho X i)xs))in occurs.
  change(P.mem C y(SpineModel.apps(frame rho' Y i)xs)).
  rewrite fresh_value in occurs|-* by exact inside.
  exact(eq_ind _(fun value=>P.mem C y value)occurs _(StoredHoleSupport.invalid C M H datum psi(parameters rho)(parameters rho')X Y(coordinate i)
    ltac:(pose proof(coordinate_bound i inside);pose proof(StoredLfpDatum.members_first C M H datum cval clause);lia)
    typed typed'(domains _ (coordinate_bound i inside))xs(fresh_arity i(length xs)admissible inside)nofit)).
Qed.
End Support.
End StoredGroupSupport.
Print Assumptions StoredGroupSupport.forward.
Print Assumptions StoredGroupSupport.discarded.
