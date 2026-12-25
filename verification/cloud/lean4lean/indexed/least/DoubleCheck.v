(** Bounded public checking of iterated composition. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomWorld BottomView BottomSelf SeedTower AtomCost.
From Joint Require BottomCheck BottomCost BottomCompare BottomAdmit DLeafSimple DLeafDecide AtomProof.
From Live Require Twins.
From Least Require Install.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition twice:= Arrows.lam (D Twins.b)
  (Arrows.lam Twins.b (Arrows.app (var 1) (Arrows.app (var 1) (var 0)))).
Fixpoint power n :=
  match n with 0=>ident Twins.b | S k=>Arrows.app twice (power k) end.
Definition example n:=Arrows.app (power n) (ident Twins.a).

Lemma powers G n :
  BottomCost.analyze G (power n)=(1,returns (D Twins.b)).
Proof.
  induction n as [|n ih];[reflexivity|].
  cbn [power BottomCost.analyze]. now rewrite ih.
Qed.

Lemma analysis G n :
  BottomCost.analyze G (example n)=(1,returns Twins.b).
Proof.
  unfold example. cbn [BottomCost.analyze]. now rewrite powers.
Qed.

Lemma scope n : Arrows.scoped 0 (example n).
Proof.
  assert (ok:Arrows.scoped 0 (power n)).
  { induction n as [|n ih];[exact (Nat.lt_0_succ _)|].
    split;[|exact ih]. cbn [twice Arrows.scoped]. lia. }
  exact (conj ok (Nat.lt_0_succ _)).
Qed.

Theorem compatible G n :
  typed (DLeafSimple.compatible bit) G (example n) Twins.b.
Proof.
  apply AtomProof.of_synth. rewrite <-BottomCost.source,analysis. reflexivity.
Qed.

Theorem charge n : Install.charge Twins.b (example n)=2.
Proof.
  unfold Install.charge,Install.total,Install.head_price,BottomAdmit.budget.
  change (BottomCost.analyze [] (Arrows.lam Twins.b (example n)))
    with (bind_cost Twins.b (BottomCost.analyze [Twins.b] (example n))).
  rewrite analysis. reflexivity.
Qed.

Theorem exact n f : Install.executes Twins.b (example n) f <-> 2<=f.
Proof. rewrite Install.general,charge. split;[tauto|intro le;exact (conj le (compatible _ n))]. Qed.

Theorem public n :
  check_declarations 2 [] (Install.inputs Twins.b (example n))=
    Accept (Install.rows Twins.b (example n)) /\
  check 2 (Install.rows Twins.b (example n)) [] empty_context Least.Install.query
    (paint Twins.b)=Accept tt.
Proof.
  destruct (proj2 (@exact n 2) (le_n 2)) as (e & hs & hq).
  pose proof (proj2 (proj2 (proj1 (@Install.public _ _ _ _ ) hs))) as eq.
  subst e. auto.
Qed.

Print Assumptions powers.
Print Assumptions analysis.
Print Assumptions scope.
Print Assumptions compatible.
Print Assumptions charge.
Print Assumptions exact.
Print Assumptions public.
