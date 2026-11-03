(** Exact weighted local-use and tier-use computations used by leafAlloc
    and tregOf. Lists model the finite arrays; modify leaves out-of-range
    indices unchanged, matching the pinned Array.modify behavior. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import AguaL.
Import ListNotations.
Set Implicit Arguments.
Module AguaLAllocationUses.
Fixpoint modifyCount i w acc := match i,acc with
  | _,[]=>[] | O,x::xs=>(x+w)::xs | Datatypes.S i,x::xs=>x::modifyCount i w xs end.
Fixpoint stmtCalls s := match s with
  | AguaL.Seq a b | AguaL.Ite _ a b=>stmtCalls a || stmtCalls b
  | AguaL.While _ a=>stmtCalls a | AguaL.Call _ _ _=>true | _=>false end.
Fixpoint exprUses w acc e := match e with
  | AguaL.Var x=>modifyCount x w acc
  | AguaL.Binary _ a b | AguaL.CmpW _ a b=>exprUses w (exprUses w acc a) b
  | AguaL.Ld8 _ i | AguaL.Ld64 _ i | AguaL.Ldc _ i | AguaL.Ld8x8 _ i=>exprUses w acc i
  | AguaL.Ld64T _ t i | AguaL.Ld32T _ t i | AguaL.Ld32H _ t i _=>exprUses w (exprUses w acc t) i
  | AguaL.Len64T _ t=>exprUses w acc t | _=>acc end.
Definition warrUses w acc a := match a with AguaL.Plain _=>acc | AguaL.Tier _ t=>exprUses w acc t end.
Fixpoint condUses w acc c := match c with
  | AguaL.Compare _ a b=>exprUses w (exprUses w acc a) b
  | AguaL.CAnd p q | AguaL.COr p q=>condUses w (condUses w acc p) q | AguaL.CNot p=>condUses w acc p end.
Fixpoint stmtUses w acc s := match s with
  | AguaL.Assign x e=>exprUses w (modifyCount x w acc) e
  | AguaL.St8 _ i e | AguaL.St64 _ i e=>exprUses w (exprUses w acc i) e
  | AguaL.Seq a b=>stmtUses w (stmtUses w acc a) b
  | AguaL.Ite c a b=>stmtUses w (stmtUses w (condUses w acc c) a) b
  | AguaL.While c a=>stmtUses (8*w) (condUses (8*w) acc c) a
  | AguaL.Return es | AguaL.Call _ _ es=>fold_left (exprUses w) es acc
  | AguaL.GSet _ e=>exprUses w acc e
  | AguaL.St64T _ t i e | AguaL.St32T _ t i e=>exprUses w (exprUses w (exprUses w acc t) i) e
  | AguaL.Copy64 d di a si n=>exprUses w (exprUses w (warrUses w (exprUses w (warrUses w acc d) di) a) si) n
  | AguaL.Copy8W d di _ si n=>exprUses w (exprUses w (exprUses w (warrUses w acc d) di) si) n
  | AguaL.Scan8 x _ i e _=>exprUses w (exprUses w (modifyCount x w acc) i) e
  | _=>acc end.
Definition tierUse w acc e := match e with AguaL.Var x=>modifyCount x w acc | _=>acc end.
Fixpoint exprTierUses w acc e := match e with
  | AguaL.Binary _ a b | AguaL.CmpW _ a b=>exprTierUses w (exprTierUses w acc a) b
  | AguaL.Ld8 _ i | AguaL.Ld64 _ i | AguaL.Ldc _ i | AguaL.Ld8x8 _ i=>exprTierUses w acc i
  | AguaL.Ld64T _ t i | AguaL.Ld32T _ t i | AguaL.Ld32H _ t i _=>exprTierUses w (tierUse w acc t) i
  | AguaL.Len64T _ t=>tierUse w acc t | _=>acc end.
Fixpoint condTierUses w acc c := match c with
  | AguaL.Compare _ a b=>exprTierUses w (exprTierUses w acc a) b
  | AguaL.CAnd p q | AguaL.COr p q=>condTierUses w (condTierUses w acc p) q | AguaL.CNot p=>condTierUses w acc p end.
Fixpoint stmtTierUses w acc s := match s with
  | AguaL.Assign _ e | AguaL.GSet _ e=>exprTierUses w acc e
  | AguaL.St8 _ i e | AguaL.St64 _ i e=>exprTierUses w (exprTierUses w acc i) e
  | AguaL.Seq a b=>stmtTierUses w (stmtTierUses w acc a) b
  | AguaL.Ite c a b=>stmtTierUses w (stmtTierUses w (condTierUses w acc c) a) b
  | AguaL.While c a=>stmtTierUses (8*w) (condTierUses (8*w) acc c) a
  | AguaL.Return es | AguaL.Call _ _ es=>fold_left (exprTierUses w) es acc
  | AguaL.St64T _ t i e | AguaL.St32T _ t i e=>exprTierUses w (exprTierUses w (tierUse w acc t) i) e
  | AguaL.Scan8 _ _ i e _=>exprTierUses w (exprTierUses w acc i) e
  | _=>acc end.
Lemma modifyCount_length i w acc : List.length (modifyCount i w acc)=List.length acc.
Proof. revert i; induction acc; intros [|i]; cbn [modifyCount List.length]; auto. Qed.
Lemma exprUses_length w e : forall acc,List.length (exprUses w acc e)=List.length acc.
Proof. induction e; intro acc; cbn [exprUses]; rewrite ?IHe,?IHe2,?IHe1,?modifyCount_length; reflexivity. Qed.
Lemma tierUse_length w e acc : List.length (tierUse w acc e)=List.length acc.
Proof. destruct e; cbn [tierUse]; auto using modifyCount_length. Qed.
Lemma exprTierUses_length w e : forall acc,List.length (exprTierUses w acc e)=List.length acc.
Proof. induction e; intro acc; cbn [exprTierUses]; rewrite ?IHe,?IHe2,?IHe1,?tierUse_length; reflexivity. Qed.
Print Assumptions exprTierUses_length.
End AguaLAllocationUses.
