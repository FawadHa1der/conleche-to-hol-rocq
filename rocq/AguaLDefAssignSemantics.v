(** Definite assignment preserves every successful result and every error of
    the complete fuel-indexed staged language, including recursive calls. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLDefAssign AguaLDefAssignAgreement.
Import ListNotations X64Words AguaL AguaLDefAssign AguaLDefAssignAgreement.
Set Implicit Arguments.
Module AguaLDefAssignSemantics.
Definition KSim N (k : stmt -> state -> result (signal*state)) :=
  forall c D R s t, (forall x, In x (snd (stmtDA c (Some D) R)) -> N x) ->
    Agree N D s t -> Related (Post N D (fst (stmtDA c (Some D) R))) (k c s) (k c t).
Lemma post_normal N D E s t : Agree N E s t ->
  (forall x, In x D -> In x E) -> Post N D (Some E) Normal s t.
Proof. intros A Sub; split; [eapply agree_mono; eauto|intros _; eauto]. Qed.
Lemma post_same N D s t : Agree N D s t -> Post N D (Some D) Normal s t.
Proof. intro A; apply post_normal; auto. Qed.
Lemma post_set N D s t x v : Agree N D s t -> Post N D (Some (insV x D)) Normal (setLoc s x v) (setLoc t x v).
Proof. intro A; apply post_normal; [apply agree_set; exact A|intros; apply insV_spec; auto]. Qed.
Lemma post_sets N D s t xs vs : Agree N D s t -> Post N D (Some (xs++D)) Normal (setLocs s xs vs) (setLocs t xs vs).
Proof. intro A; apply post_normal; [apply agree_sets; exact A|intros; apply in_or_app; auto]. Qed.
Lemma post_nonnormal N D E r s t : r<>Normal -> Agree N D s t -> Post N D E r s t.
Proof. intros H A; split; [exact A|intro C; contradiction]. Qed.
Lemma invoke_agreement p k f vs N D s t : Agree N D s t ->
  Related (fun _ => Agree N D) (invoke p k f vs s) (invoke p k f vs t).
Proof.
  intros A; unfold invoke; rewrite (proj1 A).
  destruct (lookup p f) as [fd|]; [|reflexivity].
  destruct (k (body fd) (State (heap t) (localsInit vs))) as [[r u]|e]; cbn [bind Related].
  - split; [reflexivity|split; [reflexivity|exact (proj2 A)]].
  - reflexivity.
Qed.
Ltac eval_same e A R := rewrite (@expr_agreement e _ _ _ _ A R).
Ltac finish_atomic A :=
  cbn [Related]; split; [reflexivity|];
  first [apply post_same; exact A | apply post_set; exact A |
    apply post_same; apply agree_heap; exact A | apply post_nonnormal; [discriminate|exact A]].
Theorem step_agreement p N k : KSim N k -> KSim N (step p k).
Proof.
  intro K; unfold KSim; induction c as
    [|x e|a i e|a i e|a IHa b IHb|c a IHa b IHb|c a IHa| |es|xs f args|e|g e|
      a u i e|d di a si n|d di a si n|x a i e classes|a u i e];
    intros D R s t H A; cbn [stmtDA fst snd] in H |- *; cbn [step].
  - finish_atomic A.
  - pose proof (proj1 (reads_accumulated H)) as HR. eval_same e A HR.
    destruct (evalE e t); cbn [bind]; [finish_atomic A|reflexivity].
  - pose proof (proj1 (reads_accumulated H)) as HR.
    eval_same i A (reads_left HR); eval_same e A (reads_right HR); rewrite (proj1 A).
    destruct (evalE i t), (evalE e t); cbn [bind]; try reflexivity.
    destruct (bound w (bytes (heap t) a)); [finish_atomic A|reflexivity].
  - pose proof (proj1 (reads_accumulated H)) as HR.
    eval_same i A (reads_left HR); eval_same e A (reads_right HR); rewrite (proj1 A).
    destruct (evalE i t), (evalE e t); cbn [bind]; try reflexivity.
    destruct (bound w (words (heap t) (tier0 a))); [finish_atomic A|reflexivity].
  - destruct (stmtDA a (Some D) R) as [D1 R1] eqn:EA.
    assert (HA: forall x, In x R1 -> N x).
    { intros x X; apply H; apply reads_grow; exact X. }
    pose proof (IHa D R s t) as IA; rewrite EA in IA; cbn in IA.
    specialize (IA HA A). eapply related_bind; [exact IA|].
    intros r s1 t1 PA; destruct r as [| |vs].
    + destruct (proj2 PA eq_refl) as [D' [E AG]]; subst D1.
      pose proof (IHb D' R1 s1 t1 H AG) as IB.
      eapply related_map; [|exact IB]. intros r u v P.
      eapply post_mono; [exact P|]. intros x X; eapply definitions_grow; [rewrite EA; reflexivity|exact X].
    + cbn [Related]; split; [reflexivity|apply post_nonnormal; [discriminate|exact (proj1 PA)]].
    + cbn [Related]; split; [reflexivity|apply post_nonnormal; [discriminate|exact (proj1 PA)]].
  - destruct (stmtDA a (Some D) (rdA D (condRV c) R)) as [D1 R1] eqn:EA.
    destruct (stmtDA b (Some D) R1) as [D2 R2] eqn:EB; cbn in H |- *.
    assert (HR1: forall x, In x R1 -> N x).
    { intros x X; apply H; pose proof (@reads_grow b (Some D) R1 x X) as Y; rewrite EB in Y; exact Y. }
    assert (HR0: forall x, In x (rdA D (condRV c) R) -> N x).
    { intros x X; apply HR1; pose proof (@reads_grow a (Some D) (rdA D (condRV c) R) x X) as Y; rewrite EA in Y; exact Y. }
    rewrite (@cond_agreement c N D s t A (proj1 (reads_accumulated HR0))).
    destruct (evalC c t) as [v|err]; [destruct v|]; cbn [bind]; try reflexivity.
    + pose proof (IHa D (rdA D (condRV c) R) s t) as IA; rewrite EA in IA; cbn in IA.
      eapply related_map; [|exact (IA HR1 A)]. intros; apply post_meet_left; assumption.
    + pose proof (IHb D R1 s t) as IB; rewrite EB in IB; cbn in IB.
      eapply related_map; [|exact (IB H A)]. intros; apply post_meet_right; assumption.
  - assert (HR0: forall x, In x (rdA D (condRV c) R) -> N x).
    { intros x X; apply H; apply reads_grow; exact X. }
    rewrite (@cond_agreement c N D s t A (proj1 (reads_accumulated HR0))).
    destruct (evalC c t) as [v|err]; [destruct v|]; cbn [bind]; try reflexivity.
    + eapply related_bind; [exact (IHa D (rdA D (condRV c) R) s t H A)|].
      intros r s1 t1 PA; destruct r as [| |vs].
      * exact (K (While c a) D R s1 t1 H (proj1 PA)).
      * finish_atomic (proj1 PA).
      * finish_atomic (proj1 PA).
    + finish_atomic A.
  - finish_atomic A.
  - pose proof (proj1 (reads_accumulated H)) as HR.
    rewrite (@args_agreement es N D s t A HR); destruct (evalArgs es t); cbn [bind]; [finish_atomic A|reflexivity].
  - pose proof (proj1 (reads_accumulated H)) as HR.
    rewrite (@args_agreement args N D s t A HR); destruct (evalArgs args t) as [vs|err]; cbn [bind]; [|reflexivity].
    eapply related_bind; [apply invoke_agreement; exact A|].
    intros rs s1 t1 AG; cbn [Related]; split; [reflexivity|apply post_sets; exact AG].
  - pose proof (proj1 (reads_accumulated H)) as HR. eval_same e A HR.
    destruct (evalE e t); reflexivity.
  - pose proof (proj1 (reads_accumulated H)) as HR. eval_same e A HR; rewrite (proj1 A).
    destruct (evalE e t); cbn [bind]; [finish_atomic A|reflexivity].
  - pose proof (proj1 (reads_accumulated H)) as HR.
    eval_same u A (reads_left (reads_left HR)); eval_same i A (reads_right (reads_left HR));
      eval_same e A (reads_right HR); rewrite (proj1 A).
    destruct (evalE u t), (evalE i t), (evalE e t); cbn [bind]; try reflexivity.
    destruct (bound w0 (words (heap t) (tierA a w))); [finish_atomic A|reflexivity].
  - pose proof (proj1 (reads_accumulated H)) as HR.
    rewrite (@warr_agreement d N D s t A (reads_left (reads_left (reads_left (reads_left HR))))).
    eval_same di A (reads_right (reads_left (reads_left (reads_left HR)))).
    rewrite (@warr_agreement a N D s t A (reads_right (reads_left (reads_left HR)))).
    eval_same si A (reads_right (reads_left HR)); eval_same n A (reads_right HR); rewrite (proj1 A).
    destruct (evalWarr d t), (evalE di t), (evalWarr a t), (evalE si t), (evalE n t); cbn [bind]; try reflexivity.
    destruct (blockBound w w1 (words (heap t) t0) && blockBound w0 w1 (words (heap t) t1)); [finish_atomic A|reflexivity].
  - pose proof (proj1 (reads_accumulated H)) as HR.
    rewrite (@warr_agreement d N D s t A (reads_left (reads_left (reads_left HR)))).
    eval_same di A (reads_right (reads_left (reads_left HR))).
    eval_same si A (reads_right (reads_left HR)); eval_same n A (reads_right HR); rewrite (proj1 A).
    destruct (evalWarr d t), (evalE di t), (evalE si t), (evalE n t); cbn [bind]; try reflexivity.
    destruct (blockBound w w1 (words (heap t) t0) && blockBound w0 w1 (src8 (heap t) a)); [finish_atomic A|reflexivity].
  - pose proof (proj1 (reads_accumulated H)) as HR.
    eval_same i A (reads_left HR); eval_same e A (reads_right HR); rewrite (proj1 A).
    destruct (evalE i t), (evalE e t); cbn [bind]; try reflexivity.
    destruct (Z.leb (U w) (U w0) && Z.leb (U w0) (Z.of_nat (length (src8 (heap t) a)))); [finish_atomic A|reflexivity].
  - pose proof (proj1 (reads_accumulated H)) as HR.
    eval_same u A (reads_left (reads_left HR)); eval_same i A (reads_right (reads_left HR));
      eval_same e A (reads_right HR); rewrite (proj1 A).
    destruct (evalE u t), (evalE i t), (evalE e t); cbn [bind]; try reflexivity.
    destruct (Z.ltb (Z.div (U w0) 2) (Z.of_nat (length (words (heap t) (tierA a w))))); [finish_atomic A|reflexivity].
Qed.
Theorem exec_agreement p N n : KSim N (exec p n).
Proof.
  induction n as [|n IH]; [|apply step_agreement; exact IH].
  intros c D R s t H A; reflexivity.
Qed.
End AguaLDefAssignSemantics.
