(** The checked call boundary exposes complete constructor
    interners and scratch_reset. None of those entry points or
    their helpers calls an ordinary function, and no ordinary
    function bypasses an interner to push directly. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLProtectedArray
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceWrites AguaLPendingLevelLeaves
  AguaLPendingTempListPiTables AguaLPendingTempListPiFrame AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLProtectedArray
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingLevelLeaves
  AguaLPendingTempListPiTables AguaLPendingTempListPiFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiCode.
Local Notation P := AguaCheckerSourceProgram.
Local Notation phase := AguaLPendingSliceWrites.phase.
Definition isolated f := existsb (String.eqb f)
  ["scratch_reset";
   "intern_zero";"zero_find";"zero_push";
   "intern_succ";"succ_find";"succ_push";
   "intern_max";"max_find";"max_push";
   "intern_imax";"imax_find";"imax_push";
   "intern_param";"param_find";"param_push"].
Definition dispatch f (args : list expr) :=
  negb (isolated f) ||
  (String.eqb f "scratch_reset" && Nat.eqb (List.length args) 1) ||
  existsb (fun g => String.eqb f (root (spec g)) &&
    Nat.eqb (List.length args) (argc (spec g))) families.
Fixpoint safe c := match c with
  | Seq a b | Ite _ a b => safe a && safe b
  | While _ a => safe a
  | Call _ f args => dispatch f args
  | St64 a i _ => plain c || flag a i
  | _ => plain c
  end.
Definition good f c :=
  if isolated f then arraySafeb 0 isolated c else safe c.
Definition required f c := negb (phase f) || good f c.
Definition checked (p : program) :=
  forallb (fun e => required (fst e) (body (snd e))) p.
Lemma check : checked P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma found p : checked p = true -> forall f fd,
  lookup p f = Some fd -> required f (body fd) = true.
Proof.
  induction p as [|[name code] rest IH]; intros Check f fd Find; [discriminate|].
  cbn [checked forallb fst snd] in Check. apply andb_true_iff in Check as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb f name) eqn:Eqn.
  - apply String.eqb_eq in Eqn. subst f. injection Find as Eq. subst fd. exact Head.
  - exact (IH Tail f fd Find).
Qed.
Lemma phase_code f fd :
  lookup P f = Some fd -> phase f = true -> good f (body fd) = true.
Proof.
  intros Lookup Yes. pose proof (found _ check _ _ Lookup) as Code.
  unfold required in Code. rewrite Yes in Code. exact Code.
Qed.
Local Opaque AguaCheckerSourceProgram.
Lemma syntax fuel initial owner k c s :
  site fuel initial owner k c s -> good owner c = true.
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH Prefix
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test Prefix
    |owner k outputs name args s values fd Parent IH Args Lookup].
  - exact (phase_code _ _ Lookup eq_refl).
  - unfold good in IH |- *. destruct (isolated owner) eqn:Iso;try rewrite Iso in IH; cbn [arraySafeb safe] in IH;
      exact (proj1 (proj1 (andb_true_iff _ _) IH)).
  - unfold good in IH |- *. destruct (isolated owner) eqn:Iso;try rewrite Iso in IH; cbn [arraySafeb safe] in IH;
      exact (proj2 (proj1 (andb_true_iff _ _) IH)).
  - unfold good in IH |- *. destruct (isolated owner) eqn:Iso;try rewrite Iso in IH; cbn [arraySafeb safe] in IH;
      apply andb_true_iff in IH as [A B];destruct b;assumption.
  - unfold good in IH |- *. destruct (isolated owner) eqn:Iso;try rewrite Iso in IH;exact IH.
  - exact IH.
  - exact (phase_code _ _ Lookup (proj1 (AguaLPendingSliceWrites.legal _ _ _ _ _ _
      (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Parent Args Lookup)))).
Qed.
Lemma ordinary_site fuel initial owner k c s :
  site fuel initial owner k c s -> isolated owner = false -> safe c = true.
Proof.
  intros Path Main. pose proof (syntax _ _ _ _ _ _ Path) as Code.
  unfold good in Code. rewrite Main in Code. exact Code.
Qed.
Lemma parent fuel initial owner k outputs name args s :
  site fuel initial owner k (Call outputs name args) s ->
  isolated name = false -> isolated owner = false.
Proof.
  intros Path Main. pose proof (syntax _ _ _ _ _ _ Path) as Code.
  unfold good in Code. destruct (isolated owner) eqn:Iso;[|reflexivity]. try rewrite Iso in Code.
  change (isolated name = true) in Code. rewrite Main in Code. discriminate.
Qed.
End AguaLPendingTempListPiCode.
Print Assumptions AguaLPendingTempListPiCode.ordinary_site AguaLPendingTempListPiCode.parent.
