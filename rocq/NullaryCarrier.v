(** A nonrecursive constant operator gives every nullary singleton member
    a subsingleton carrier, even when some other member has no closed-model
    witness. The empty fallback and actual least-fixed-point intersection
    are both handled; no source checker soundness premise is used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple TupleTower Syntax Denotes Semantics HoleMono IndexedCtor.
Import ListNotations.
Unset Implicit Arguments.
Module NullaryCarrier.
Section Model.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Local Notation "x ∈ y":=(P.mem C x y)(at level 50).
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)(w k:nat)(u:nat->nat)
  (indices:nat->V)(frame:(nat->V)->nat->V)(fields results:nat->list(list Expr)).
Local Abbreviation op:=(IndexedConstructors.operator C M H cval env phi w u indices frame fields results).
Local Abbreviation carrier:=(IndexedConstructors.carrier C M H cval env phi w k u indices frame fields results).
Hypothesis constant:forall x y n,op x n=op y n.
Lemma fibre_single:forall rho iw ess idx z,z ∈ IndexedConstructors.blockFibre C M H cval env phi w iw rho[[]]ess idx->
  z=IndexedConstructors.injection C M w 0[].
Proof.
  intros rho iw ess idx z hz;apply(IndexedConstructors.blockFibre_members C M H cval env phi)in hz as[j[fs[xs[hj[hfit[hidx he]]]]]].
  destruct j as[|j];[inversion hj;subst fs|destruct j;discriminate].
  destruct xs;[exact he|contradiction].
Qed.
Theorem member_value:forall m, m<k->fields m=[[]]->forall idx z,idx ∈ indices m->z ∈ P.app C M(carrier m)idx->
  z=IndexedConstructors.injection C M w 0[].
Proof.
  intros m hm hf idx z hi hz.
  destruct(P.decide M(exists l,Tuples.IsClosedTuple C M w k indices op l))as[[l hl]|hn].
  - set(q:=fun n=>if n =? m then op l m else l n).
    assert(hq:Tuples.IsClosedTuple C M w k indices op q).
    { split.
      - intros n hn;unfold q;destruct(n =? m)eqn:he;[apply Nat.eqb_eq in he;subst n|exact(proj1 hl n hn)].
        unfold IndexedConstructors.operator;apply(Families.famOf_mem_famSpace C M H);intros i hii.
        apply(IndexedConstructors.blockFibre_strictU C M H cval env phi);rewrite hf;intros fs hfs hw;destruct hfs as[<-|hfs];[exact I|contradiction].
      - intros n hn i hii a ha;rewrite(constant q l n)in ha;unfold q.
        destruct(n =? m)eqn:he;[apply Nat.eqb_eq in he;subst n;exact ha|exact(proj2 hl n hn i hii a ha)]. }
    pose proof(Tuples.lfpTuple_le C M H w k indices op q hq m hm idx hi z hz)as hmem.
    unfold q in hmem;rewrite Nat.eqb_refl in hmem.
    rewrite(IndexedConstructors.operator_fibre C M H cval env phi w u indices frame fields results l m idx hi),hf in hmem.
    eapply fibre_single;exact hmem.
  - unfold IndexedConstructors.carrier in hz;rewrite(Tuples.lfpTuple_of_not C M w k indices op hn m)in hz.
    rewrite(Families.app_famOf C M H _ _ _ hi)in hz;exfalso;exact(P.not_mem_empty M H z hz).
Qed.
Theorem subsingleton:forall m,m<k->fields m=[[]]->forall idx x y,idx ∈ indices m->
  x ∈ P.app C M(carrier m)idx->y ∈ P.app C M(carrier m)idx->x=y.
Proof. intros;rewrite(member_value _ H0 H1 _ _ H2 H3),(member_value _ H0 H1 _ _ H2 H4);reflexivity. Qed.
End Model.
Print Assumptions subsingleton.
End NullaryCarrier.
