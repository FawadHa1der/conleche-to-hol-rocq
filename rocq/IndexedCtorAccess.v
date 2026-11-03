(** Accessibility assembles the indexed constructor operator's closed tuple.
    These are the source LfpDatum.FitAcc -> AccTuple -> closed_of_acc steps.
    The per-fit support premise is stated on actual interpreted field spines;
    deriving it from field positivity is a separate stage. TupleExt and
    TreeMeta remain explicit classical metatheory, outside P.Ops/P.Laws. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Access
  Syntax Denotes Semantics HoleMono TupleTower IndexedCtor.
Import ListNotations.
Unset Implicit Arguments.
Module IndexedConstructorAccess.
Module I := IndexedConstructors.
Module A := Accessibility.
Module T := Tuples.
Module F := Families.
Module TT := TupleTowers.
Module HM := HoleMonotonicity.
Section Derived.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Local Notation "x ∈ y" := (P.mem C x y) (at level 50).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Variables (cval : Name -> (Name -> nat) -> V) (env : Env) (phi : Name -> nat)
  (w k : nat) (indexLevel : nat -> nat) (indices : nat -> V) (frame : (nat -> V) -> nat -> V)
  (fields results : nat -> list (list Expr)).
Local Abbreviation op := (I.operator C M H cval env phi w indexLevel indices frame fields results).
Local Abbreviation carrier := (I.carrier C M H cval env phi w k indexLevel indices frame fields results).
Definition FitsAt x m idx j fs xs := nth_error (fields m) j = Some fs /\
  HM.SpineFit cval env phi (frame x) fs xs /\
  I.indexValue C M H cval env phi (indexLevel m) (HM.consList xs (frame x)) (nth j (results m) []) = idx.
Definition FitAcc bound := forall x, T.InTupleSpace C M w k indices x ->
  forall m idx j fs xs, m < k -> idx ∈ indices m -> FitsAt x m idx j fs xs ->
  exists b (g : V -> nat*(V*V)), F.Subset C b bound /\
    (forall q, q ∈ b -> A.InTup C M k indices x (g q)) /\
    forall y, T.InTupleSpace C M w k indices y ->
      (forall q, q ∈ b -> A.InTup C M k indices y (g q)) -> FitsAt y m idx j fs xs.
Theorem fitAcc_operator : forall bound, FitAcc bound -> A.AccTuple C M w k indices k indices op bound.
Proof.
  intros bound hfit x hx m hm idx hi z hz.
  rewrite (I.operator_fibre C M H cval env phi w indexLevel indices frame fields results x m idx hi) in hz.
  apply (I.blockFibre_members C M H) in hz as [j [fs [xs [hfs [hsp [hidx he]]]]]].
  destruct (hfit x hx m idx j fs xs hm hi (conj hfs (conj hsp hidx))) as [b [g [hb [hg ht]]]].
  exists b,g; split; [exact hb|split; [exact hg|]].
  intros y hy hs; rewrite (I.operator_fibre C M H cval env phi w indexLevel indices frame fields results y m idx hi).
  apply (I.blockFibre_members C M H); exists j,fs,xs.
  destruct (ht y hy hs) as [hc [hf hr]]; auto.
Qed.
Lemma fitAcc_mono : forall bound, FitAcc bound -> T.MonoTuple C M w k indices op.
Proof. intros bound ha; apply (A.AccTuple_mono C M w k indices op bound); apply fitAcc_operator; exact ha. Qed.
Context (TupleExt : forall f g : nat -> V, (forall n, f n = g n) -> f = g)
  (TreeMeta : P.Meta (A.BT V)).
Theorem fitAcc_closed : forall bound,
  (w <> 0 -> bound ∈ P.tg C M w) -> FitAcc bound ->
  (forall x, T.InTupleSpace C M w k indices x -> forall m, m < k -> forall fs, In fs (fields m) ->
    w <> 0 -> TT.BoundS C M w (TT.teleOfFields C M H cval env phi (frame x) fs)) ->
  exists l, T.IsClosedTuple C M w k indices op l.
Proof.
  intros bound hb ha hfields; apply (A.AccW_closed C M H TupleExt TreeMeta).
  - exists bound; split; [exact hb|apply fitAcc_operator; exact ha].
  - apply (I.operator_maps C M H); exact hfields.
Qed.
Theorem constructor_mem_accessible_carrier : forall bound,
  (w <> 0 -> bound ∈ P.tg C M w) -> FitAcc bound ->
  (forall x, T.InTupleSpace C M w k indices x -> forall m, m < k -> forall fs, In fs (fields m) ->
    w <> 0 -> TT.BoundS C M w (TT.teleOfFields C M H cval env phi (frame x) fs)) ->
  forall m idx j fs xs, m < k -> idx ∈ indices m -> FitsAt carrier m idx j fs xs ->
  I.injection C M w j xs ∈ P.app C M (carrier m) idx.
Proof.
  intros bound hb ha hfields m idx j fs xs hm hi [hfs [hsp hidx]].
  eapply (I.constructor_mem_carrier C M H cval env phi w k indexLevel indices frame fields results).
  - apply (fitAcc_closed bound hb ha hfields).
  - apply (fitAcc_mono bound ha).
  - apply (I.operator_maps C M H); exact hfields.
  - exact hm.
  - exact hi.
  - exact hfs.
  - exact hsp.
  - exact hidx.
Qed.
End Derived.
End IndexedConstructorAccess.
Print Assumptions IndexedConstructorAccess.fitAcc_closed.
Print Assumptions IndexedConstructorAccess.constructor_mem_accessible_carrier.
