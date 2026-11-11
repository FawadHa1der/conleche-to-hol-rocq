(** BasisLfp.lean's one-member, unparameterized, unindexed datum. The
    tuple operator reads its only input fibre at the proof point. The
    carrier theorem derives equality with a proposed least closed set;
    it does not posit a fixed-point or model equation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  Family Tuple TupleTower HoleMono HoleFrame StoredLfpDatum.
Import ListNotations.
Unset Implicit Arguments.
Module StoredUnaryFamily.
Module D:=StoredLfpDatum.
Section Unary.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(name:Name)(level:(Name->nat)->nat)(fibre:V->V)(injection:nat->list V->V)
  (count:nat)(ctor:nat->Name)(fields:nat->list Expr).
Definition datum:D.Data V:={|
  D.frozenEnv:=Env_empty;D.frozenValues:=fun _ _=>P.empty C M;
  D.names:=[name];D.members:=1;D.width:=1;D.level:=level;
  D.params:=fun _=>[];D.ownParams:=fun _ _=>[];D.indexFields:=fun _ _=>[];
  D.indexLevel:=fun _ _=>0;
  D.operator:=fun _ _ X _=>Families.famOf C M(fun _=>fibre(P.app C M(X 0)(P.pt C M)))(P.unit C M);
  D.injection:=fun _ _=>injection;D.constructorCount:=fun _=>count;D.constructorName:=fun _=>ctor;
  D.fields:=fun _ _=>fields;D.resultIndices:=fun _ _ _=>[]
|}.
Lemma indices:forall psi rho c,D.indices C M H datum psi rho c=P.unit C M.
Proof. reflexivity. Qed.
Lemma point_index:forall psi rho c,P.mem C(P.pt C M)(D.indices C M H datum psi rho c).
Proof. intros;rewrite indices;apply(P.mem_sing H);reflexivity. Qed.
Lemma operator_app:forall psi rho X c,P.app C M(D.operator datum psi rho X c)(P.pt C M)=
  fibre(P.app C M(X 0)(P.pt C M)).
Proof. intros;exact(Families.app_famOf C M H (fun _=>fibre(P.app C M(X 0)(P.pt C M))) (P.unit C M)(P.pt C M)(proj2(P.mem_sing H _ _)eq_refl)). Qed.
Lemma frame:forall psi rho X,D.frame C M H datum psi rho X=push(P.app C M(X 0)(P.pt C M))rho.
Proof. reflexivity. Qed.
Theorem carrier:forall psi rho value,
  P.mem C value(Families.strictU C M(level psi))->Families.Subset C(fibre value)value->
  (forall S,P.mem C S(Families.strictU C M(level psi))->Families.Subset C(fibre S)S->Families.Subset C value S)->
  P.app C M(D.carrier C M H datum psi rho 0)(P.pt C M)=value.
Proof.
  intros psi rho value hv closed least.
  set(tuple:=fun _:nat=>Families.famOf C M(fun _=>value)(P.unit C M)).
  assert(hclosed:Tuples.IsClosedTuple C M(level psi)1(D.indices C M H datum psi rho)
    (D.operator datum psi rho)tuple).
  { split.
    - intros c hc;change(P.mem C(tuple c)(Families.famSpace C M(level psi)(P.unit C M))).
      apply(Families.famOf_mem_famSpace C M H);intros;exact hv.
    - intros c hc t ht x hx;rewrite indices in ht;apply(P.mem_sing H)in ht;subst t.
      rewrite operator_app in hx.
      unfold tuple in hx|-*;rewrite(Families.app_famOf C M H)in hx|-* by(apply(P.mem_sing H);reflexivity).
      exact(closed x hx). }
  apply(Families.subset_antisymm C H).
  - pose proof(Tuples.lfpTuple_le C M H(level psi)1(D.indices C M H datum psi rho)(D.operator datum psi rho)
      tuple hclosed 0 ltac:(lia)(P.pt C M)(point_index psi rho 0))as sub.
    change(Families.Subset C(P.app C M(D.carrier C M H datum psi rho 0)(P.pt C M))
      (P.app C M(tuple 0)(P.pt C M)))in sub.
    unfold tuple in sub;rewrite(Families.app_famOf C M H)in sub by(apply(P.mem_sing H);reflexivity);exact sub.
  - apply(Tuples.subset_app_lfpTuple C M H(level psi)1(D.indices C M H datum psi rho)(D.operator datum psi rho)
      (ex_intro _ tuple hclosed)0(P.pt C M)value ltac:(lia)(point_index psi rho 0)hv).
    intros X hX;apply least.
    + exact(Families.famSpace_app C M H(level psi)(D.indices C M H datum psi rho 0)(X 0)(P.pt C M)
        (proj1 hX 0 ltac:(lia))(point_index psi rho 0)).
    + intros x hx;apply(proj2 hX 0 ltac:(lia)(P.pt C M)(point_index psi rho 0)x).
      rewrite operator_app;exact hx.
Qed.
End Unary.
End StoredUnaryFamily.
Print Assumptions StoredUnaryFamily.carrier.
