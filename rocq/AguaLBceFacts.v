(** Meaning of the actual forward analysis: finite source bounds, equality
    tests, pure expressions, and preservation when relevant locals agree. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBce.
Import ListNotations X64Words X64CompilerBin AguaLBce.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLBceFacts.
Definition keyLength l k := match k with
  | KB a=>Z.of_nat (List.length (AguaL.bytes (AguaL.heap l) a))
  | KW a=>Z.of_nat (List.length (AguaL.words (AguaL.heap l) a))
  | KH a=>2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) a))
  | KT a t=>match AguaL.evalE t l with AguaL.Ok v=>Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a v)))|_=>0 end
  | KU a t=>match AguaL.evalE t l with AguaL.Ok v=>2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a v)))|_=>0 end end.
Record Holds fa l : Prop := {
  holds_lt : forall k e,In (k,e) (lt fa) -> pure e=true /\ keyPure k=true /\
    forall v,AguaL.evalE e l=AguaL.Ok v -> U v<keyLength l k;
  holds_hi : forall x n,In (x,n) (hi fa) -> U (AguaL.locals l x)<Z.of_N n
}.
Definition FHolds fa l := match fa with None=>False|Some fa=>Holds fa l end.
Definition SameSizes l l' :=
  (forall a,List.length (AguaL.bytes (AguaL.heap l') a)=List.length (AguaL.bytes (AguaL.heap l) a)) /\
  (forall a,List.length (AguaL.words (AguaL.heap l') a)=List.length (AguaL.words (AguaL.heap l) a)).
Lemma holds_empty l : Holds empty l.
Proof. constructor; intros; contradiction. Qed.
Lemma unsignedN_Z w : Z.of_N (unsignedN w)=U w.
Proof. unfold unsignedN; rewrite Z2N.id; [reflexivity|apply (proj1 (U_range w))]. Qed.
Lemma modulusN_Z : Z.of_N modulusN=wordModulus.
Proof. reflexivity. Qed.
Lemma binEq_eq a b : binEq a b=true -> a=b.
Proof. unfold binEq; destruct (bin_eq_dec a b); congruence. Qed.
Theorem beqP_eq a b : beqP a b=true -> a=b.
Proof.
  revert b; induction a; intros other H; destruct other; cbn [beqP] in H; try discriminate.
  - apply eqb_spec in H; subst; reflexivity.
  - apply Nat.eqb_eq in H; subst; reflexivity.
  - apply andb_true_iff in H; destruct H as [H B]; apply andb_true_iff in H; destruct H as [O A].
    apply binEq_eq in O; apply IHa1 in A; apply IHa2 in B; subst; reflexivity.
Qed.
Lemma tierEq_eq a b : AguaL.tierEq a b=true -> a=b.
Proof.
  destruct a as [a ah],b as [b bh].
  change (Nat.eqb a b && Bool.eqb ah bh=true -> AguaL.Tiered a ah=AguaL.Tiered b bh).
  rewrite andb_true_iff,Nat.eqb_eq,Bool.eqb_true_iff; intros [E F]; subst; reflexivity.
Qed.
Theorem keyEq_eq a b : keyEq a b=true -> a=b.
Proof.
  destruct a,b; cbn [keyEq]; intros H; try discriminate.
  - apply Nat.eqb_eq in H; subst; reflexivity.
  - apply tierEq_eq in H; subst; reflexivity.
  - apply andb_true_iff in H; destruct H as [A B]; apply Nat.eqb_eq in A; apply beqP_eq in B; subst; reflexivity.
  - apply tierEq_eq in H; subst; reflexivity.
  - apply andb_true_iff in H; destruct H as [A B]; apply Nat.eqb_eq in A; apply beqP_eq in B; subst; reflexivity.
Qed.
Theorem pure_total e l : pure e=true -> exists v,AguaL.evalE e l=AguaL.Ok v.
Proof.
  induction e; cbn [pure AguaL.evalE]; intro P; try discriminate; eauto.
  apply andb_true_iff in P; destruct P as [A B]; destruct (IHe1 A) as [va EA]; destruct (IHe2 B) as [vb EB].
  rewrite EA,EB; eexists; reflexivity.
Qed.
Theorem pure_frame e l l' : pure e=true ->
  (forall y,readsV y e=true -> AguaL.locals l' y=AguaL.locals l y) -> AguaL.evalE e l'=AguaL.evalE e l.
Proof.
  induction e; cbn [pure]; intros P Loc; try discriminate.
  - reflexivity.
  - cbn [AguaL.evalE]; rewrite Loc; [reflexivity|apply Nat.eqb_refl].
  - apply andb_true_iff in P; destruct P as [A B]; cbn [AguaL.evalE].
    rewrite (IHe1 A), (IHe2 B); [reflexivity| |]; intros y Y; apply Loc;
      cbn [readsV]; apply orb_true_iff; auto.
Qed.
Theorem keyLength_frame k l l' : keyPure k=true ->
  (forall y,keyReadsV y k=true -> AguaL.locals l' y=AguaL.locals l y) -> SameSizes l l' ->
  keyLength l' k=keyLength l k.
Proof.
  destruct k; cbn [keyPure keyReadsV keyLength]; intros P Loc [B W].
  - rewrite B; reflexivity.
  - rewrite W; reflexivity.
  - rewrite (pure_frame e l l' P Loc); destruct (AguaL.evalE e l); [rewrite W|]; reflexivity.
  - rewrite W; reflexivity.
  - rewrite (pure_frame e l l' P Loc); destruct (AguaL.evalE e l); [rewrite W|]; reflexivity.
Qed.
Theorem holds_frame fa l l' : Holds fa l ->
  (forall k e,In (k,e) (lt fa) -> forall y,keyReadsV y k || readsV y e=true -> AguaL.locals l' y=AguaL.locals l y) ->
  (forall x n,In (x,n) (hi fa) -> AguaL.locals l' x=AguaL.locals l x) -> SameSizes l l' -> Holds fa l'.
Proof.
  intros H LL LH Sizes; constructor.
  - intros k e Member; destruct (holds_lt H k e Member) as [P [K Bound]]; split; [exact P|]; split; [exact K|].
    intros v E; rewrite (pure_frame e l l' P) in E.
    + rewrite (@keyLength_frame k l l' K); [exact (Bound v E)| |exact Sizes].
      intros y Y; eapply LL; [exact Member|apply orb_true_iff; auto].
    + intros y Y; eapply LL; [exact Member|apply orb_true_iff; auto].
  - intros x n Member; rewrite (LH x n Member); exact (holds_hi H x n Member).
Qed.
Print Assumptions holds_frame.
End AguaLBceFacts.
