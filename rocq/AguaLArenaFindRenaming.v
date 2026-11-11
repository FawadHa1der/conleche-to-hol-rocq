(** The exact-table constructor template uses lvF: tier local zero is fixed,
    and all other template locals move past the key inputs. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLMapSource AguaLMapState AguaLAssignBlock
  AguaLArenaFindCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLMapSource AguaLMapState AguaLAssignBlock AguaLArenaFindCode.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLArenaFindRenaming.
Definition lvF nk x := if Nat.eqb x 0 then 0 else x+nk.
Theorem lv_injective nk : Injective (lvF nk).
Proof.
  intros x y Same; unfold lvF in Same; destruct (Nat.eqb x 0) eqn:X,(Nat.eqb y 0) eqn:Y;
    apply Nat.eqb_eq in X || apply Nat.eqb_neq in X;
    apply Nat.eqb_eq in Y || apply Nat.eqb_neq in Y; lia.
Qed.
Definition exactQuery nk := match nk with
  | 0=>Const (W 0)|1=>Var 1|_=>Binary BOr (Var 1) (Binary BShl (Var 2) (Const (W 32))) end.
Definition exactQueryValue nk s := match nk with
  | 0=>W 0|1=>locals s 1|_=>evalBin BOr (locals s 1) (evalBin BShl (locals s 2) (W 32)) end.
Definition keyedFindBody sa nk := Seq (mapS (lvF nk) (findHead sa))
  (Seq (Assign (lvF nk 7) (exactQuery nk))
    (Seq (mapS (lvF nk) (exactFindLoop sa)) (Stop (Const (W 0))))).
Definition exactKeyedFind sa nk := FunDecl (2+nk) (10+nk) (keyedFindBody sa nk).
Lemma exact_query_eval nk s : evalE (exactQuery nk) s=Ok (exactQueryValue nk s).
Proof. destruct nk as [|[|nk]]; reflexivity. Qed.
Theorem mapped_head_key_frame nk sa p k s r t :
  step p k (mapS (lvF nk) (findHead sa)) s=Ok (r,t) -> exactQueryValue nk t=exactQueryValue nk s.
Proof.
  intro Run; pose proof (assign_block_frame p k (mapS (lvF nk) (findHead sa)) [lvF nk 2;lvF nk 9;lvF nk 8;lvF nk 6;lvF nk 3] s r t eq_refl Run) as [_ [_ Loc]].
  destruct nk as [|[|nk]]; [reflexivity| |]; cbn [exactQueryValue]; rewrite ?Loc; try reflexivity;
    cbn [mapS findHead assignOutputs lvF Nat.eqb app In]; intuition lia.
Qed.
Print Assumptions mapped_head_key_frame.
End AguaLArenaFindRenaming.
