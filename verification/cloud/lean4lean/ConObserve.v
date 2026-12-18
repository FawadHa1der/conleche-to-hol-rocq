From ConLeche Require Import SetTheory Syntax Denotes Semantics.
From Joint Require Import Continuation.
Set Implicit Arguments.

Definition ePred (X : Expr) := EForall X (ESort LZero).
Definition eObserve (A B : Expr) := EForall A (ePred (ePred B)).

Section Terms.
Context {V : Type} `{ST : SetTheory V}.
Variable cval : Name -> (Name -> nat) -> V.
Variable env : Env.
Variable phi : Name -> nat.

Lemma ePred_denotes (rho : nat -> V) (X : Expr) :
  WellDenoted cval env phi rho (ePred X) <->
  WellDenoted cval env phi rho X /\ IsTy (interp cval env phi rho X).
Proof.
  unfold ePred. simpl. split.
  - intros [H [HT _]]. now split.
  - intros [H HT]. split; [exact H |]. split; [exact HT |].
    split; intros; [exact I | exact (IsTy_typeU 0)].
Qed.

Theorem eObserve_denotes (rho : nat -> V) (A B : Expr) :
  WellDenoted cval env phi rho (eObserve A B) <->
  WellDenoted cval env phi rho (EForall A B).
Proof.
  unfold eObserve. cbn [WellDenoted].
  split; intros [HA [HT [HB HB']]]; split; [exact HA | |exact HA |];
    split; [exact HT | |exact HT |]; split; intros x Hx.
  - pose proof (proj1 (ePred_denotes (push x rho) (ePred B)) (HB x Hx)) as [Hp _].
    exact (proj1 (proj1 (ePred_denotes (push x rho) B) Hp)).
  - pose proof (proj1 (ePred_denotes (push x rho) (ePred B)) (HB x Hx)) as [Hp _].
    exact (proj2 (proj1 (ePred_denotes (push x rho) B) Hp)).
  - apply ePred_denotes. split.
    + apply ePred_denotes. split; [exact (HB x Hx) | exact (HB' x Hx)].
    + apply IsTy_piV.
  - apply IsTy_piV.
Qed.

Theorem eObserve_interp (rho : nat -> V) (A B : Expr) :
  interp cval env phi rho (eObserve A B) =
    observeSpace (interp cval env phi rho A)
                 (fun x => interp cval env phi (push x rho) B).
Proof. reflexivity. Qed.

Theorem eObserve_exact (rho rho' : nat -> V) (A B A' B' : Expr) :
  interp cval env phi rho (eObserve A B) = interp cval env phi rho' (eObserve A' B') <->
  interp cval env phi rho A = interp cval env phi rho' A' /\
  forall x, x ∈ˢ interp cval env phi rho A ->
    interp cval env phi (push x rho) B = interp cval env phi (push x rho') B'.
Proof. rewrite !eObserve_interp. exact (observe_exact _ _ _ _). Qed.

Theorem eObserve_forget (rho rho' : nat -> V) (A B A' B' : Expr) :
  interp cval env phi rho (eObserve A B) = interp cval env phi rho' (eObserve A' B') ->
  interp cval env phi rho (EForall A B) = interp cval env phi rho' (EForall A' B').
Proof.
  intro H. apply eObserve_exact in H. destruct H as [HA HB].
  simpl. rewrite <- HA. exact (piV_congr HB).
Qed.

End Terms.

Print Assumptions eObserve_denotes.
Print Assumptions eObserve_interp.
Print Assumptions eObserve_exact.
Print Assumptions eObserve_forget.

Lemma eObserve_liftN (n k : nat) (A B : Expr) :
  liftN n k (eObserve A B) = eObserve (liftN n k A) (liftN n (S k) B).
Proof. reflexivity. Qed.

Lemma eObserve_inst (k : nat) (A B t : Expr) :
  inst (eObserve A B) t k = eObserve (inst A t k) (inst B t (S k)).
Proof. reflexivity. Qed.

Lemma eObserve_instL (ks : list Name) (us : list Level) (A B : Expr) :
  instL ks us (eObserve A B) = eObserve (instL ks us A) (instL ks us B).
Proof. reflexivity. Qed.

Print Assumptions eObserve_liftN.
Print Assumptions eObserve_inst.
Print Assumptions eObserve_instL.
