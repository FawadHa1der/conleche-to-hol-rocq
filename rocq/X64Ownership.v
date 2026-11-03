(** Successful concrete execution cannot unmap an owned byte. External
    memory effects are excluded by All, exactly as in the upstream machine.
    This invariant strengthens any already-proved block contract. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Layout X64Hoare X64MemoryOwnership.
Import X64Words X64 X64Layout X64Hoare X64MemoryOwnership.
Set Implicit Arguments.
Module X64Ownership.
Fixpoint WeakAll {A} (Q : A -> Prop) (e : effect A) : Prop := match e with
  | Done x=>Q x | Invalid=>True
  | ReadAccess _ _ k | WriteAccess _ _ k | ExecAccess _ _ k=>WeakAll Q k
  | ExternalLoad _ _ _ _ | ExternalStore _ _ _ _ _=>True
  | Undefined k=>forall b,WeakAll Q (k b) end.
Lemma all_weak_pair A (P Q : A -> Prop) e : All P e -> WeakAll Q e -> All (fun x=>P x /\ Q x) e.
Proof. induction e; cbn; intros; try tauto; eauto. Qed.
Definition Keeps before after := PreservesOwnership (dmem before) (dmem after).
Lemma keeps_refl d : Keeps d d.
Proof. apply ownership_refl. Qed.
Lemma keeps_trans d t u : Keeps d t -> Keeps t u -> Keeps d u.
Proof. apply ownership_trans. Qed.
Lemma weak_readMem A n d a (k : word -> data -> effect A) Q :
  (forall v,WeakAll Q (k v d)) -> WeakAll Q (readMem n d a k).
Proof. intro H; unfold readMem; destruct (load n (dmem d) a); cbn; auto. Qed.
Lemma weak_readRM A n d a (k : word -> data -> effect A) Q :
  (forall v,WeakAll Q (k v d)) -> WeakAll Q (readRM n d a k).
Proof. intro H; destruct a; cbn [readRM]; [apply H|apply weak_readMem,H]. Qed.
Lemma weak_readOp A d o (k : word -> data -> effect A) Q :
  (forall v,WeakAll Q (k v d)) -> WeakAll Q (readOp d o k).
Proof. intro H; destruct o; cbn [readOp]; [apply weak_readRM,H|apply H]. Qed.
Lemma weak_writeMem A n d a v (k : data -> effect A) Q :
  (forall t,Keeps d t -> WeakAll Q (k t)) -> WeakAll Q (writeMem n d a v k).
Proof.
  intro H; unfold writeMem; destruct (load n (dmem d) a); cbn [WeakAll]; [|exact I].
  apply H; apply store_ownership.
Qed.
Lemma weak_writeRM A n d a v (k : data -> effect A) Q :
  (forall t,Keeps d t -> WeakAll Q (k t)) -> WeakAll Q (writeRM n d a v k).
Proof.
  intro H; destruct a; cbn [writeRM].
  - apply H; apply ownership_refl.
  - apply weak_writeMem,H.
Qed.
Theorem interp_keeps A ls pc i d (next : data -> effect A) jump Q :
  (forall t,Keeps d t -> WeakAll Q (next t)) ->
  (forall a t,Keeps d t -> WeakAll Q (jump a t)) ->
  WeakAll Q (interp ls pc i d next jump).
Proof.
  intros N J; destruct i; cbn [interp].
  - apply weak_readOp; intro v; apply weak_writeRM; intros t T; apply N,T.
  - apply weak_readRM; intro v; apply weak_writeRM; intros t T; apply N,T.
  - apply weak_readMem; intro v; apply N; apply ownership_refl.
  - apply N; apply ownership_refl.
  - destruct b; cbn [interp];
      repeat (first [apply weak_readOp; intro|apply weak_readRM; intro]);
      try (cbn [WeakAll]; intro);
      apply weak_writeRM; intros t T; apply N,T.
  - apply weak_readRM; intro a; apply weak_readOp; intro b; apply N; apply ownership_refl.
  - apply weak_readRM; intro a; apply weak_readOp; intro b; cbn [undefinedProduct WeakAll].
    intros sf zf af pf; apply N; apply ownership_refl.
  - apply weak_readRM; intro b; cbn [undefinedProduct WeakAll].
    intros sf zf af pf; apply N; apply ownership_refl.
  - apply weak_readRM; intro a. destruct (Z.eqb (shiftCount d c) 0).
    + apply weak_writeRM; intros t T; apply N,T.
    + cbn [WeakAll]; intro af. destruct (Z.eqb (shiftCount d c) 1).
      * apply weak_writeRM; intros t T; apply N,T.
      * cbn [WeakAll]; intro ofl; apply weak_writeRM; intros t T; apply N,T.
  - apply weak_readRM; intro v; apply N; apply ownership_refl.
  - apply weak_readOp; intro v; apply weak_writeMem; intros t T; apply N,T.
  - apply weak_readMem; intro v; apply weak_writeRM; intros t T; apply N,T.
  - apply J; apply ownership_refl.
  - destruct (test c (status d)); [apply J|apply N]; apply ownership_refl.
  - apply weak_writeMem; intros t T; apply J,T.
  - apply weak_readMem; intro v; apply J; apply ownership_refl.
  - apply weak_readRM; intro v; apply weak_writeMem; intros t T; apply N,T.
Qed.
Theorem step_keeps e s P : step e s P ->
  step e s (fun t=>P t /\ Keeps (machine s) (machine t)).
Proof.
  unfold step,execute; destruct (fetch e (pc s)) as [[i n]|] eqn:F; [|contradiction].
  intro H; apply all_weak_pair; [exact H|]. cbn [WeakAll].
  apply interp_keeps; cbn [WeakAll machine]; auto.
Qed.
Theorem eventually_keeps e Q s : Eventually e Q s ->
  Eventually e (fun t=>Q t /\ Keeps (machine s) (machine t)) s.
Proof.
  intro H; induction H as [s H|s P S N IH].
  - apply Ev_done; split; [exact H|apply keeps_refl].
  - eapply Ev_step; [apply step_keeps; exact S|].
    intros t [P0 K]. eapply eventually_weaken; [|apply IH; exact P0].
    intros u [Q0 K0]; split; [exact Q0|eapply keeps_trans; eauto].
Qed.
Theorem triple_keeps code P Q d : P d -> Triple code P Q ->
  Triple code (fun t=>t=d) (fun t=>Q t /\ Keeps d t).
Proof.
  intros Pd T p h k s K C E N; subst s.
  assert (Run : Eventually (hostExecutable h)
    (fun t=>pc t=addrOf h (k+List.length code) /\ Q (machine t)) (State d (addrOf h k))).
  { eapply T; [exact C|exact Pd|]. intros t H; apply Ev_done; split; [reflexivity|exact H]. }
  apply eventually_keeps in Run. eapply eventually_trans; [exact Run|].
  intros [t pc0] [[Pc Qt] Kt]; cbn [machine pc] in *; subst pc0; apply N; auto.
Qed.
Print Assumptions triple_keeps.
End X64Ownership.
