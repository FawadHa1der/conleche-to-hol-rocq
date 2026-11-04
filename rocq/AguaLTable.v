(** The pinned compiler's full descriptor table and checked layout map.
    Its proof fields are the upstream finite layout/ROM-length checks;
    they do not assert compiler or machine refinement. Existing compiler
    code consumes the exact offset projection defined below. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLCompileContext AguaLFunctionTrees.
Import ListNotations X64Words AguaLCompileContext AguaLFunctionTrees.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLTable.
Definition tier1 a := AguaL.Tiered a true.
Definition arrayCode a := N.of_nat (2*AguaL.arr a+(if AguaL.hi a then 1 else 0)).
Definition arrayAtD xs i := nth i xs (AguaL.tier0 0).
Definition optionN_eq a b := match a,b with Some a,Some b=>N.eqb a b|None,None=>true|_,_=>false end.
Definition optionNat_eq a b := match a,b with Some a,Some b=>Nat.eqb a b|None,None=>true|_,_=>false end.
Definition layoutCheck nb nw xs tree :=
  Nat.eqb (List.length xs) (nb+nw) &&
  treeAll (fun key pos=>Nat.ltb pos (nb+nw) && optionN_eq (option_map arrayCode (nth_error xs pos)) (Some key)) tree &&
  forallb (fun i=>optionNat_eq (treeFind (arrayCode (arrayAtD xs i)) tree) (Some i)) (seq 0 (nb+nw)) &&
  forallb (fun i=>negb (AguaL.hi (arrayAtD xs i))) (seq 0 nb) &&
  forallb (fun i=>negb (AguaL.hi (arrayAtD xs i)) ||
    (Nat.ltb nb i && AguaL.tierEq (arrayAtD xs (i-1)) (AguaL.tier0 (AguaL.arr (arrayAtD xs i))))) (seq 0 (nb+nw)).
Record descriptorTable := DescriptorTable {
  nb : nat; nw : nat; arrAt : list AguaL.tiered; lmap : ntree;
  layOk : layoutCheck nb nw arrAt lmap=true;
  rom : list byte; nres : nat; ng : nat; mins : list (N*nat); tbl : option (nat*nat);
  romLen : nat; romLen_eq : romLen=List.length rom
}.
Definition wAt t := arrayAtD (arrAt t).
Definition width t p := if p <? nb t then 1 else 8.
Definition dom8 t a := match treeFind (arrayCode (AguaL.tier0 a)) (lmap t) with Some p=>p <? nb t|None=>false end.
Definition dom64 t a := match treeFind (arrayCode a) (lmap t) with Some p=>nb t <=? p|None=>false end.
Definition pos64 t a := match treeFind (arrayCode a) (lmap t) with Some p=>p|None=>0 end.
Definition pos8 t a := pos64 t (AguaL.tier0 a).
Definition dbase (t:descriptorTable) p := (16+8*Z.of_nat p)%Z.
Definition dlen t p := (16+8*Z.of_nat (nb t+nw t)+8*Z.of_nat p)%Z.
Definition dlen32 t p := (16+16*Z.of_nat (nb t+nw t)+8*Z.of_nat p)%Z.
Definition base8 t a := dbase t (pos8 t a).
Definition len8 t a := dlen t (pos8 t a).
Definition base64 t a := dbase t (pos64 t a).
Definition len64 t a := dlen t (pos64 t a).
Definition len32 t a := dlen32 t (pos64 t a).
Fixpoint lookupMinimum key xs := match xs with []=>0|(k,v)::xs=>if N.eqb key k then v else lookupMinimum key xs end.
Definition min64 t a := lookupMinimum (arrayCode a) (mins t).
Definition tbl64 t a := match tbl t with Some (id,off)=>if negb (AguaL.hi a) && Nat.eqb (AguaL.arr a) id then Some off else None|None=>None end.
Definition min64t t a := Nat.min (min64 t (AguaL.tier0 a)) (min64 t (tier1 a)).
Definition romWords t := (romLen t+7)/8.
Definition romBase t := (16+24*Z.of_nat (nb t+nw t))%Z.
Definition nxres t := nres t-maxRes.
Definition resBase t := (romBase t+8*Z.of_nat (romWords t))%Z.
Definition resOff t i := (resBase t+8*Z.of_nat (i-maxRes))%Z.
Definition globBase t := (resBase t+8*Z.of_nat (nxres t))%Z.
Definition globOff t g := (globBase t+8*Z.of_nat g)%Z.
Definition args t := (globBase t+8*Z.of_nat (ng t))%Z.
Definition tblBase t := 64*((16+24*(nb t+nw t)+8*romWords t+8*nxres t+8*ng t+32+63)/64).
Definition projectTable t := Table (globOff t) (len8 t) (base8 t) (len64 t) (base64 t) (len32 t)
  (romBase t) (rom t) (min64 t) (tbl64 t) (resOff t).
Definition tier32Ok t a e := match e with AguaL.Const v=>dom64 t (AguaL.tierA a v)|_=>dom64 t (tier1 a) end.
Lemma arrayCode_injective a b : arrayCode a=arrayCode b -> a=b.
Proof.
  destruct a as [a ah],b as [b bh]; unfold arrayCode; cbn [AguaL.arr AguaL.hi].
  intro Eq; apply Nat2N.inj in Eq; destruct ah,bh; assert (a=b) by lia; subst b; try reflexivity; lia.
Qed.
Lemma optionN_eq_true a b : optionN_eq a b=true -> a=b.
Proof. destruct a,b; cbn [optionN_eq]; try discriminate; intro E; [apply N.eqb_eq in E; subst|]; reflexivity. Qed.
Lemma optionNat_eq_true a b : optionNat_eq a b=true -> a=b.
Proof. destruct a,b; cbn [optionNat_eq]; try discriminate; intro E; [apply Nat.eqb_eq in E; subst|]; reflexivity. Qed.
Theorem layout_check_parts t : List.length (arrAt t)=nb t+nw t /\
  treeAll (fun key pos=>Nat.ltb pos (nb t+nw t) && optionN_eq (option_map arrayCode (nth_error (arrAt t) pos)) (Some key)) (lmap t)=true /\
  (forall i,i<nb t+nw t -> treeFind (arrayCode (wAt t i)) (lmap t)=Some i) /\
  (forall i,i<nb t -> AguaL.hi (wAt t i)=false) /\
  (forall i,i<nb t+nw t -> AguaL.hi (wAt t i)=true -> nb t<i /\ AguaL.tierEq (wAt t (i-1)) (AguaL.tier0 (AguaL.arr (wAt t i)))=true).
Proof.
  pose proof (layOk t) as Check; unfold layoutCheck in Check; rewrite !andb_true_iff in Check.
  destruct Check as [[[[Size All] Find] Byte] Tier]; apply Nat.eqb_eq in Size.
  split; [exact Size|split; [exact All|split]].
  - intros i Bound; apply optionNat_eq_true; apply forallb_forall with (x:=i) in Find; [exact Find|apply in_seq; lia].
  - split.
    + intros i Bound; apply forallb_forall with (x:=i) in Byte; [apply negb_true_iff in Byte; exact Byte|apply in_seq; lia].
    + intros i Bound Hi; apply forallb_forall with (x:=i) in Tier; [|apply in_seq; lia].
      change (negb (AguaL.hi (wAt t i)) || (Nat.ltb (nb t) i && AguaL.tierEq (wAt t (i-1)) (AguaL.tier0 (AguaL.arr (wAt t i))))=true) in Tier.
      rewrite Hi in Tier; cbn [negb orb] in Tier; apply andb_true_iff in Tier; destruct Tier as [Order Eq]; apply Nat.ltb_lt in Order; auto.
Qed.
Print Assumptions arrayCode_injective.
Print Assumptions layout_check_parts.
End AguaLTable.
