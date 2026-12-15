(** Pending-record component of ConAgua/Arena/Checker.lean, LoopR.pendPush.
    Each append writes three words, then updates the control cell. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArrayWrites AguaLArenaMemory
  AguaLArenaWriteRecordValue AguaLEnvRec AguaLPendingCell AguaLPendingItem AguaLPendingDecode.
Import ListNotations X64Words AguaL AguaLArrayWrites AguaLArenaMemory
  AguaLArenaWriteRecordValue AguaLEnvRec AguaLPendingCell AguaLPendingDecode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingAppend.

Definition payload m c g i v :=
  let q := mul (W 3) c in
  let a := tier0 137 in
  set64 (set64 (set64 m a q g) a (add q (W 1)) i) a (add q (W 2)) v.
Definition pendPushMem m g i v :=
  let c := readWord m (tier0 1) (W 130) in
  set64 (payload m c g i v) (tier0 1) (W 130) (add c (W 1)).

Lemma active_pool m g i v : erecP (pendPushMem m g i v) = erecP m.
Proof.
  unfold erecP, erecTop, pendPushMem. cbn zeta.
  rewrite read_word_set64_index by discriminate. reflexivity.
Qed.

Local Opaque U W add mul readWord decVG.

Lemma next_count m g i v :
  U (readWord m (tier0 1) (W 130)) < pendingLimit ->
  bound (W 130) (words m (tier0 1)) = true ->
  pendCount (pendPushMem m g i v) = Datatypes.S (pendCount m).
Proof.
  intros Small Control. unfold pendCount, pendPushMem. cbn zeta.
  rewrite read_word_here by exact Control.
  set (c := readWord m (tier0 1) (W 130)) in *.
  assert (One : U (W 1) = 1) by (rewrite U_W; reflexivity).
  pose proof (U_range c). unfold pendingLimit in Small.
  rewrite add_unsigned, One, Z.mod_small by (unfold wordModulus; lia). lia.
Qed.

Lemma appended_words m g i v :
  U (readWord m (tier0 1) (W 130)) < pendingLimit ->
  let n := pendCount m in let a := words m (tier0 137) in
  words (pendPushMem m g i v) (tier0 137) =
    setAt (setAt (setAt a (3*n) g) (3*n+1) i) (3*n+2) v.
Proof.
  intro Small. unfold pendCount, pendPushMem. cbn zeta.
  set (c := readWord m (tier0 1) (W 130)) in *.
  set (q := mul (W 3) c).
  change (setZ (setZ (setZ (words m (tier0 137)) (U q) g)
    (U (add q (W 1))) i) (U (add q (W 2))) v =
    setAt (setAt (setAt (words m (tier0 137)) (3*Z.to_nat (U c)) g)
      (3*Z.to_nat (U c)+1) i) (3*Z.to_nat (U c)+2) v).
  destruct (AguaLPendingItem.addresses c Small) as [Base Last]. fold q in Base, Last.
  pose proof (U_range c). unfold pendingLimit in Small.
  assert (One : U (W 1) = 1) by (rewrite U_W; reflexivity).
  assert (Middle : U (add q (W 1)) = 3 * U c + 1).
  { rewrite add_unsigned, Base, One. apply Z.mod_small. unfold wordModulus. lia. }
  rewrite !setZ_nonnegative by exact (proj1 (U_range _)).
  assert (A : Z.to_nat (U q) = (3 * Z.to_nat (U c))%nat) by lia.
  assert (B : Z.to_nat (U (add q (W 1))) = (3 * Z.to_nat (U c) + 1)%nat) by lia.
  assert (C : Z.to_nat (U (add q (W 2))) = (3 * Z.to_nat (U c) + 2)%nat) by lia.
  rewrite A,B,C. reflexivity.
Qed.

Local Lemma other (a : list word) p x j :
  j <> p -> nth_error (setAt a p x) j = nth_error a j.
Proof. intro Ne. rewrite nth_setAt, (proj2 (Nat.eqb_neq j p) Ne). reflexivity. Qed.

Local Lemma here (a : list word) p x :
  (p < List.length a)%nat -> nth_error (setAt a p x) p = Some x.
Proof.
  intro Inside. rewrite nth_setAt, Nat.eqb_refl.
  destruct (nth_error a p) eqn:Read; [reflexivity|].
  apply nth_error_None in Read. lia.
Qed.

Theorem append m pend g i v group :
  PendR m pend ->
  decVG (erecP m) (Z.to_nat (U g)) = Some group ->
  U (readWord m (tier0 1) (W 130)) < pendingLimit ->
  (3 * pendCount m + 2 < List.length (words m (tier0 137)))%nat ->
  bound (W 130) (words m (tier0 1)) = true ->
  PendR (pendPushMem m g i v)
    (pend ++ [Pending group (Z.to_nat (U i)) (Z.to_nat (U v))]).
Proof.
  intros [Count Recs Limit] Group Small Room Control.
  pose proof (next_count m g i v Small Control) as Next.
  pose proof (appended_words m g i v Small) as Words. cbn zeta in Words.
  pose proof (active_pool m g i v) as Pool.
  constructor.
  - rewrite Next, Count, app_length. cbn [List.length]. lia.
  - intros j Inside. rewrite app_length in Inside. cbn [List.length] in Inside.
    destruct (Nat.lt_ge_cases j (List.length pend)) as [Old|New].
    + rewrite app_nth1 by exact Old.
      eapply recs_ext with (m:=m).
      * rewrite Pool. intros k w Read. exact Read.
      * intros k Low. rewrite Words. rewrite !other by lia. reflexivity.
      * apply Recs, Old.
    + assert (Last : j = List.length pend) by lia. subst j.
      rewrite nth_middle, <- Count.
      apply decPend_spec. exists g,i,v. rewrite Pool, Words.
      split; [rewrite other by lia; rewrite other by lia; apply here; lia|].
      split; [rewrite other by lia; apply here; rewrite setAt_length; lia|].
      split; [apply here; rewrite !setAt_length; lia|].
      split; [exact Group|]. split; reflexivity.
  - rewrite Next. unfold pendCount. pose proof (U_range (readWord m (tier0 1) (W 130))). lia.
Qed.

End AguaLPendingAppend.
Print Assumptions AguaLPendingAppend.append.
