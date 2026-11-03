(** Exact temporary-demand functions and stack addresses of the pinned
    compiler, plus byte-address separation for recursive expression spills. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames
  AguaL AguaLCompilerLeaf AguaLCompilerCompose.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Frames AguaLCompilerLeaf.
Set Implicit Arguments.
Module AguaLTemps.
Open Scope nat_scope.
Definition isSimple e := match e with
  | AguaL.Const _ | AguaL.Var _ | AguaL.Glob _ | AguaL.Len8 _ | AguaL.Len64 _=>true
  | _=>false end.
Fixpoint tempsE e : nat := match e with
  | AguaL.Binary _ a b | AguaL.CmpW _ a b=>
    if isSimple b then tempsE a else Nat.max (tempsE a) (1+tempsE b)
  | AguaL.Ld8 _ i | AguaL.Ld64 _ i | AguaL.Ldc _ i | AguaL.Ld8x8 _ i=>tempsE i
  | AguaL.Ld64T _ t i | AguaL.Ld32T _ t i | AguaL.Ld32H _ t i _=>
    if isSimple t then tempsE i else Nat.max (tempsE t) (1+tempsE i)
  | AguaL.Len64T _ t=>tempsE t
  | _=>0 end.
Fixpoint tempsC c : nat := match c with
  | AguaL.Compare _ a b=>if isSimple b then tempsE a else Nat.max (tempsE a) (1+tempsE b)
  | AguaL.CAnd p q | AguaL.COr p q=>Nat.max (tempsC p) (tempsC q)
  | AguaL.CNot p=>tempsC p end.
Fixpoint tempsArgs i es : nat := match es with
  | []=>0 | e::es=>Nat.max (Nat.max (i+1) (i+tempsE e)) (tempsArgs (i+1) es) end.
Fixpoint tempsEs es : nat := match es with []=>0 | e::es=>Nat.max (tempsE e) (tempsEs es) end.
Fixpoint tempsSB s : nat := match s with
  | AguaL.Skip | AguaL.Break=>0
  | AguaL.Assign _ e | AguaL.Stop e | AguaL.GSet _ e=>tempsE e
  | AguaL.Return es=>Nat.max 1 (tempsArgs 0 es)
  | AguaL.St8 _ i e | AguaL.St64 _ i e | AguaL.St64T _ _ i e | AguaL.St32T _ _ i e=>
    if isSimple e then tempsE i else Nat.max (tempsE i) (1+tempsE e)
  | AguaL.Seq a b=>Nat.max (tempsSB a) (tempsSB b)
  | AguaL.Ite c a b=>Nat.max (tempsC c) (Nat.max (tempsSB a) (tempsSB b))
  | AguaL.While c a=>Nat.max (tempsC c) (tempsSB a)
  | AguaL.Call _ _ args=>tempsArgs 0 args
  | AguaL.Copy64 _ _ _ _ _ | AguaL.Copy8W _ _ _ _ _=>1
  | AguaL.Scan8 _ _ _ _ _=>0 end.
Definition frameWords fd := (AguaL.nlocals fd+tempsSB (AguaL.body fd))%nat.
Definition tmpOff nl t := (8*Z.of_nat (nl+t))%Z.
Definition tmpAddr sp nl t := offset sp (8*(nl+t)).
Definition tempRegion sp nl first count q :=
  exists j,(first<=j<first+count)%nat /\ region (tmpAddr sp nl j) 8 q.

Lemma tmpAddr_slot d nl t : addr d (slot RSP (tmpOff nl t))=tmpAddr (regs d RSP) nl t.
Proof.
  unfold addr,slot,tmpOff,tmpAddr,offset; cbn [base index displacement].
  rewrite Nat2Z.inj_mul. cbn [Z.of_nat]. f_equal; ring.
Qed.
Lemma temp_zero sp nl t q : ~tempRegion sp nl t 0 q.
Proof. intros [j [H R]]; lia. Qed.
Lemma temp_mono sp nl first count first' count' :
  (first'<=first)%nat -> (first+count<=first'+count')%nat ->
  forall q,tempRegion sp nl first count q -> tempRegion sp nl first' count' q.
Proof. intros A B q [j [H R]]; exists j; split; [lia|exact R]. Qed.
Lemma temp_one sp nl t q : region (tmpAddr sp nl t) 8 q -> tempRegion sp nl t 1 q.
Proof. intro H; exists t; split; [lia|exact H]. Qed.
Theorem temp_spill_disjoint sp nl t count :
  (8*Z.of_nat (nl+t+1+count)<=wordModulus)%Z ->
  forall i,(i<8)%nat -> ~tempRegion sp nl (t+1) count (offset (tmpAddr sp nl t) i).
Proof.
  intros Bound i I [j [[Jlo Jhi] [k [K E]]]].
  unfold tmpAddr in E; rewrite !offset_add in E.
  assert (N : (8*(nl+t)+i=8*(nl+j)+k)%nat).
  { apply (@offset_injective sp); [| |exact E];
      rewrite Nat2Z.inj_add,Nat2Z.inj_mul; cbn [Z.of_nat];
      repeat rewrite Nat2Z.inj_add in Bound; lia. }
  lia.
Qed.
Theorem local_temp_disjoint sp nl first count x :
  (x<nl)%nat -> (8*Z.of_nat (nl+first+count)<=wordModulus)%Z ->
  forall i,(i<8)%nat -> ~tempRegion sp nl first count (offset (offset sp (8*x)) i).
Proof.
  intros X Bound i I [j [[Jlo Jhi] [k [K E]]]].
  unfold tmpAddr in E; rewrite !offset_add in E.
  assert (N : (8*x+i=8*(nl+j)+k)%nat).
  { apply (@offset_injective sp); [| |exact E];
      rewrite Nat2Z.inj_add,Nat2Z.inj_mul; cbn [Z.of_nat];
      repeat rewrite Nat2Z.inj_add in Bound; lia. }
  lia.
Qed.
Theorem binary_fallback_regions sp nl t op a b : isSimple b=false ->
  forall q, union (union (tempRegion sp nl t (tempsE a)) (region (tmpAddr sp nl t) 8))
    (tempRegion sp nl (t+1) (tempsE b)) q ->
    tempRegion sp nl t (tempsE (AguaL.Binary op a b)) q.
Proof.
  intros Simple q [[A|A]|A]; cbn [tempsE]; rewrite Simple.
  - eapply temp_mono with (first:=t) (count:=tempsE a); [lia| |exact A]. pose proof (Nat.le_max_l (tempsE a) (1+tempsE b)); lia.
  - eapply temp_mono with (first:=t) (count:=1); [lia| |apply temp_one; exact A].
    pose proof (Nat.le_max_r (tempsE a) (1+tempsE b)); lia.
  - eapply temp_mono with (first:=t+1) (count:=tempsE b); [lia| |exact A]. pose proof (Nat.le_max_r (tempsE a) (1+tempsE b)); lia.
Qed.
Print Assumptions temp_spill_disjoint.
End AguaLTemps.
