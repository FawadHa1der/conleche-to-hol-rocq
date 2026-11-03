(** Exact idempotence of the loop-head fact filter, without extensionality
    axioms or a semantic replacement for the executable analysis. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith.
From ConLeche Require Import AguaL AguaLBce.
Import ListNotations AguaLBce.
Set Implicit Arguments.
Module AguaLBceKill.
Lemma filter_all A (xs : list A) : filter (fun _=>true) xs=xs.
Proof. induction xs; cbn [filter]; congruence. Qed.
Lemma filter_twice A (f g : A -> bool) xs : filter f (filter g xs)=filter (fun x=>g x && f x) xs.
Proof.
  induction xs as [|x xs IH]; [reflexivity|]; cbn [filter]; destruct (g x) eqn:G, (f x) eqn:F; cbn [filter andb]; rewrite ?F,IH; reflexivity.
Qed.
Lemma filter_idem A (f : A -> bool) xs : filter f (filter f xs)=filter f xs.
Proof. rewrite filter_twice; apply filter_ext; intros x; apply andb_diag. Qed.
Definition keepLt xs f := forallb (fun x=>negb (keyReadsV x (fst f)) && negb (readsV x (snd f))) xs.
Definition keepHi xs (f : nat*N) := forallb (fun x=>negb (Nat.eqb (fst f) x)) xs.
Theorem killAll_eq fa xs : killAll fa xs=Facts (filter (keepLt xs) (lt fa)) (filter (keepHi xs) (hi fa)).
Proof.
  revert fa; induction xs as [|x xs IH]; intros [lts his].
  - cbn [killAll lt hi]; unfold keepLt,keepHi; cbn [forallb]; rewrite !filter_all; reflexivity.
  - cbn [killAll]; rewrite IH; cbn [kill lt hi]; rewrite !filter_twice.
    f_equal; apply filter_ext; intros [a b]; reflexivity.
Qed.
Theorem killAll_idem fa xs : killAll (killAll fa xs) xs=killAll fa xs.
Proof. rewrite !killAll_eq; cbn [lt hi]; rewrite !filter_idem; reflexivity. Qed.
Theorem headF_idem fa s : headF (headF fa s) s=headF fa s.
Proof. destruct fa; cbn [headF option_map]; [rewrite killAll_idem|]; reflexivity. Qed.
Print Assumptions headF_idem.
End AguaLBceKill.
