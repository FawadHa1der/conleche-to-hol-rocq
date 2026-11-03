(** Source-state framing for the complete forward bounds analysis: array
    sizes survive every memory update and copy; assignments retain facts
    independent of the assigned locals and install proved value bounds. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBce AguaLBceFacts AguaLBceBounds AguaLBceOperations AguaLBceLoads.
Import ListNotations X64Words AguaLBce AguaLBceFacts AguaLBceBounds AguaLBceOperations AguaLBceLoads.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLBceState.
Lemma sizes_refl l : SameSizes l l.
Proof. split; reflexivity. Qed.
Lemma sizes_trans l m r : SameSizes l m -> SameSizes m r -> SameSizes l r.
Proof. intros [A B] [C D]; split; intro x; [rewrite C,A|rewrite D,B]; reflexivity. Qed.
Lemma sizes_heap l l' : AguaL.heap l'=AguaL.heap l -> SameSizes l l'.
Proof. intro E; split; intro a; rewrite E; reflexivity. Qed.
Lemma setZ_length A (xs : list A) i v : List.length (AguaL.setZ xs i v)=List.length xs.
Proof.
  revert i; induction xs; intros i; cbn [AguaL.setZ List.length]; [reflexivity|].
  destruct (Z.eqb i 0); [reflexivity|]; destruct (0 <? i); [cbn [List.length]; rewrite IHxs|]; reflexivity.
Qed.
Lemma size_set8 m a i v b : List.length (AguaL.bytes (AguaL.set8 m a i v) b)=List.length (AguaL.bytes m b).
Proof.
  cbn [AguaL.set8 AguaL.bytes]; destruct (Nat.eqb b a) eqn:E; [apply Nat.eqb_eq in E; subst b; apply setZ_length|reflexivity].
Qed.
Lemma size_set64 m a i v b : List.length (AguaL.words (AguaL.set64 m a i v) b)=List.length (AguaL.words m b).
Proof.
  cbn [AguaL.set64 AguaL.words]; destruct (AguaL.tierEq b a) eqn:E; [apply tierEq_eq in E; subst b; apply setZ_length|reflexivity].
Qed.
Lemma sizes_set8 l a i v : SameSizes l (AguaL.setHeap l (AguaL.set8 (AguaL.heap l) a i v)).
Proof. split; intro b; [apply size_set8|reflexivity]. Qed.
Lemma sizes_set64 l a i v : SameSizes l (AguaL.setHeap l (AguaL.set64 (AguaL.heap l) a i v)).
Proof. split; intro b; [reflexivity|apply size_set64]. Qed.
Lemma sizes_set32 l a i v : SameSizes l (AguaL.setHeap l (AguaL.set32 (AguaL.heap l) a i v)).
Proof. apply sizes_set64. Qed.
Lemma sizes_setGlobal l g v : SameSizes l (AguaL.setHeap l (AguaL.setGlobal (AguaL.heap l) g v)).
Proof. split; reflexivity. Qed.
Lemma size_copy64 n m d di s si :
  (forall a,List.length (AguaL.bytes (AguaL.copy64 m d di s si n) a)=List.length (AguaL.bytes m a)) /\
  (forall a,List.length (AguaL.words (AguaL.copy64 m d di s si n) a)=List.length (AguaL.words m a)).
Proof.
  revert m di si; induction n; intros m di si; [split; reflexivity|].
  cbn [AguaL.copy64]; destruct (IHn (AguaL.set64 m d di (AguaL.getD (W 0) (AguaL.words m s) (U si)))
    (add di (W 1)) (add si (W 1))) as [B Wd].
  split; intro a; [rewrite B; reflexivity|rewrite Wd; apply size_set64].
Qed.
Lemma size_copy8w n m d di bs si :
  (forall a,List.length (AguaL.bytes (AguaL.copy8w m d di bs si n) a)=List.length (AguaL.bytes m a)) /\
  (forall a,List.length (AguaL.words (AguaL.copy8w m d di bs si n) a)=List.length (AguaL.words m a)).
Proof.
  revert m di si; induction n; intros m di si; [split; reflexivity|].
  cbn [AguaL.copy8w]; destruct (IHn (AguaL.set64 m d di (W (UB (AguaL.getD (B 0) bs (U si)))))
    (add di (W 1)) (add si (W 1))) as [Bytes Words].
  split; intro a; [rewrite Bytes; reflexivity|rewrite Words; apply size_set64].
Qed.
Theorem holds_memOnly fa l l' : Holds fa l -> (forall y,AguaL.locals l' y=AguaL.locals l y) ->
  SameSizes l l' -> Holds fa l'.
Proof. intros H Loc Sizes; eapply holds_frame; eauto. Qed.
Lemma setLoc_out l x v y : y<>x -> AguaL.locals (AguaL.setLoc l x v) y=AguaL.locals l y.
Proof. intro N; cbn [AguaL.setLoc AguaL.locals]; rewrite (proj2 (Nat.eqb_neq y x) N); reflexivity. Qed.
Lemma setLoc_here l x v : AguaL.locals (AguaL.setLoc l x v) x=v.
Proof. cbn [AguaL.setLoc AguaL.locals]; rewrite Nat.eqb_refl; reflexivity. Qed.
Lemma setLocs_out xs l vs y : ~In y xs -> AguaL.locals (AguaL.setLocs l xs vs) y=AguaL.locals l y.
Proof.
  revert l vs; induction xs as [|x xs IH]; intros l vs Not; [reflexivity|].
  cbn [AguaL.setLocs]; rewrite IH; [apply setLoc_out; intro E; apply Not; left; symmetry; exact E|].
  intro InY; apply Not; right; exact InY.
Qed.
Lemma setLocs_heap xs l vs : AguaL.heap (AguaL.setLocs l xs vs)=AguaL.heap l.
Proof. revert l vs; induction xs; intros; cbn [AguaL.setLocs]; [reflexivity|rewrite IHxs; reflexivity]. Qed.
Theorem holds_setFact fa l x e v : Holds fa l -> AguaL.evalE e l=AguaL.Ok v ->
  Holds (setFact fa x e) (AguaL.setLoc l x v).
Proof.
  intros H E; assert (Keep : Holds (kill (addLoads fa (loads e)) x) (AguaL.setLoc l x v)).
  { apply holds_kill with (l:=l); [apply holds_addLoads; [exact H|eapply loads_sound,E]|apply setLoc_out|apply sizes_heap; reflexivity]. }
  unfold setFact; destruct (hiE (hi fa) e) as [n|] eqn:Bound; [|exact Keep].
  constructor; [exact (holds_lt Keep)|].
  intros y m [Eq|Member].
  - inversion Eq; subst y m; rewrite setLoc_here; eapply hiE_sound; [exact (holds_hi H)|exact Bound|exact E].
  - exact (holds_hi Keep y m Member).
Qed.
Print Assumptions holds_setFact.
End AguaLBceState.
