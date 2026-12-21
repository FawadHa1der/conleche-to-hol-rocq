Require Import List PeanoNat.
(* A standalone fragment. Conversion is an explicit parameter. *)
Inductive tree := leaf (n:nat) | arr (l r:tree).
Inductive tm (A:Type) :=
| var (i:nat) | lam (a:A) (b:tm A) | app (f x:tm A).
Arguments var {A}.
Arguments lam {A}.
Arguments app {A}.

Fixpoint scoped {A} (n:nat) (t:tm A) : Prop :=
 match t with
 | var i => i < n
 | lam _ b => scoped (S n) b
 | app f x => scoped n f /\ scoped n x
 end.

Section Typing.
Variable conv : tree -> tree -> Prop.
Inductive typed : list tree -> tm tree -> tree -> Prop :=
| lookup G i T : List.nth_error G i = Some T -> typed G (var i) T
| introT G A b B : typed (cons A G) b B -> typed G (lam A b) (arr A B)
| elimT G A f x B : typed G f (arr A B) -> typed G x A -> typed G (app f x) B
| changeT G t A B : typed G t A -> conv A B -> typed G t B.

Theorem many_types (collapse:forall A B, conv A B) t :
 forall G T, scoped (length G) t -> typed G t T.
Proof.
 induction t; intros G T H; simpl in H.
 - apply List.nth_error_Some in H.
   destruct (List.nth_error G i) eqn:E; [|contradiction].
   eapply changeT; [apply lookup; exact E|apply collapse].
 - eapply changeT with (A:=arr a a); [apply introT; apply IHt; exact H|apply collapse].
 - destruct H. eapply elimT with (A:=T); auto.
Qed.
End Typing.

Fixpoint label {A B} (h:A->B) (t:tm A) : tm B :=
 match t with
 | var i => var i
 | lam a b => lam (h a) (label h b)
 | app f x => app (label h f) (label h x)
 end.
Fixpoint lift {A} (d:nat) (t:tm A) : tm A :=
 match t with
 | var i => var (if Nat.leb d i then S i else i)
 | lam a b => lam a (lift (S d) b)
 | app f x => app (lift d f) (lift d x)
 end.
Fixpoint sub {A} (d:nat) (x t:tm A) : tm A :=
 match t with
 | var i => if Nat.eqb i d then x else var (if Nat.ltb d i then pred i else i)
 | lam a b => lam a (sub (S d) (lift 0 x) b)
 | app f y => app (sub d x f) (sub d x y)
 end.
Inductive step {A} : tm A -> tm A -> Prop :=
| beta a b x : step (app (lam a b) x) (sub 0 x b)
| under a b c : step b c -> step (lam a b) (lam a c)
| left f g x : step f g -> step (app f x) (app g x)
| right f x y : step x y -> step (app f x) (app f y).

Section Simulation.
Context {A B:Type} (h:A->B).
Lemma shift_map t : forall d, label h (lift d t) = lift d (label h t).
Proof. induction t; simpl; intros; f_equal; auto. Qed.
Lemma sub_map t : forall d x, label h (sub d x t) = sub d (label h x) (label h t).
Proof.
 induction t; simpl; intros.
 - destruct (Nat.eqb i d); reflexivity.
 - rewrite IHt, shift_map. reflexivity.
 - rewrite IHt1, IHt2. reflexivity.
Qed.
Theorem simulate t u : step t u -> step (label h t) (label h u).
Proof.
 intro H. induction H; simpl.
 - rewrite sub_map. constructor.
 - apply under. assumption.
 - apply left. assumption.
 - apply right. assumption.
Qed.
End Simulation.
Theorem roundtrip (T:tree) (t:tm unit) :
 label (fun _ => tt) (label (fun _ => T) t) = t.
Proof. induction t; simpl; try destruct a; congruence. Qed.
Print Assumptions many_types.
Print Assumptions simulate.
Print Assumptions roundtrip.

Lemma scoped_label {A B} (h:A->B) t : forall n,
 scoped n (label h t) <-> scoped n t.
Proof. induction t; simpl; intros; firstorder. Qed.

Theorem embedding (conv:tree->tree->Prop) (collapse:forall A B, conv A B)
 (binder:tree) (t:tm unit) (closed:scoped 0 t) :
 let compile := label (fun _:unit => binder) in
 (forall T, typed conv nil (compile t) T) /\
 (forall u, step t u <-> step (compile t) (compile u)).
Proof.
 intros compile. split.
 - intro T. apply many_types; auto. unfold compile. apply scoped_label. exact closed.
 - intro u. split; [apply simulate|].
   unfold compile. intro H.
   apply (simulate (fun _:tree => tt)) in H.
   rewrite !roundtrip in H. exact H.
Qed.
Print Assumptions embedding.

(* For a single leaf, one recursive equation suffices. *)
Inductive mono : tree -> Prop :=
| base : mono (leaf 0)
| join A B : mono A -> mono B -> mono (arr A B).

Inductive eqT : tree -> tree -> Prop :=
| reflT A : eqT A A
| symT A B : eqT A B -> eqT B A
| transT A B C : eqT A B -> eqT B C -> eqT A C
| congrT A B C D : eqT A C -> eqT B D -> eqT (arr A B) (arr C D)
| unfoldT : eqT (leaf 0) (arr (leaf 0) (leaf 0)).

Lemma fold_tree T : mono T -> eqT T (leaf 0).
Proof.
 induction 1; [constructor|].
 eapply transT; [apply congrT; eassumption|apply symT; apply unfoldT].
Qed.

Theorem recursive_type (t:tm unit) : forall G,
 scoped (length G) t -> Forall (eq (leaf 0)) G ->
 forall T, mono T -> typed eqT G (label (fun _ => leaf 0) t) T.
Proof.
 induction t; intros G H HG T HT; simpl in *;
 eapply changeT with (A:=leaf 0); try (apply symT; now apply fold_tree).
 - apply lookup. revert i H. induction HG; intros.
   + inversion H.
   + subst. destruct i; [reflexivity|]. apply IHHG. now apply PeanoNat.Nat.succ_lt_mono.
 - eapply changeT; [|apply symT; apply unfoldT].
   apply introT. apply IHt; [exact H|constructor; auto|constructor].
 - destruct H. eapply elimT with (A:=leaf 0).
   + apply IHt1; auto. repeat constructor.
   + apply IHt2; auto. constructor.
Qed.
Print Assumptions recursive_type.
