(** Finite source observations and their frame laws for recursive expression
    lowering. No assertion ranges over locals absent from the expression. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64 X64Frames AguaL AguaLCompilerLeaf
  AguaLOperands AguaLCompilerDirect AguaLCompilerSimple AguaLLeafObservation AguaLTemps.
Import ListNotations X64Words X64 X64Frames AguaLCompilerLeaf AguaLOperands
  AguaLCompilerDirect AguaLCompilerSimple AguaLLeafObservation AguaLTemps.
Set Implicit Arguments.
Module AguaLExprInputs.
Fixpoint leaves e : list AguaL.expr := match e with
  | AguaL.Binary _ a b | AguaL.CmpW _ a b=>leaves a++leaves b
  | AguaL.Ld8 _ i | AguaL.Ld64 _ i | AguaL.Ldc _ i | AguaL.Ld8x8 _ i=>leaves i
  | AguaL.Ld64T _ t i | AguaL.Ld32T _ t i | AguaL.Ld32H _ t i _=>leaves t++leaves i
  | AguaL.Len64T _ t=>leaves t
  | _=>[e] end.
Definition Inputs ctx l d e := forall x,In x (leaves e) -> forall v,
  AguaL.evalE x l=AguaL.Ok v -> Ready ctx x d v.
Definition ProtectedLeaves ctx e d A := forall x,In x (leaves e) ->
  forall o,leafOperand ctx x=Some o -> Protected A d o.
Inductive Arithmetic : AguaL.expr -> Prop :=
| ArithmeticLeaf : forall e,isSimple e=true -> Arithmetic e
| ArithmeticBinary : forall op a b,Arithmetic a -> Arithmetic b -> Arithmetic (AguaL.Binary op a b).
Inductive Scalar : AguaL.expr -> Prop :=
| ScalarLeaf : forall e,isSimple e=true -> Scalar e
| ScalarBinary : forall op a b,Scalar a -> Scalar b -> Scalar (AguaL.Binary op a b)
| ScalarCompare : forall c a b,Scalar a -> Scalar b -> Scalar (AguaL.CmpW c a b).
Lemma leaves_simple e : isSimple e=true -> leaves e=[e].
Proof. destruct e; cbn [isSimple leaves]; intro H; try discriminate; reflexivity. Qed.
Lemma inputs_simple ctx l d e v : Inputs ctx l d e -> isSimple e=true ->
  AguaL.evalE e l=AguaL.Ok v -> Ready ctx e d v.
Proof. intros I S V; apply (I e); [rewrite leaves_simple by exact S; now left|exact V]. Qed.
Lemma inputs_binary ctx l d op a b : Inputs ctx l d (AguaL.Binary op a b) <->
  Inputs ctx l d a /\ Inputs ctx l d b.
Proof.
  unfold Inputs; cbn [leaves]; split.
  - intro H; split; intros x I v V; apply H; [apply in_or_app; auto|exact V|apply in_or_app; auto|exact V].
  - intros [A B] x I v V; apply in_app_or in I; destruct I; [apply A|apply B]; auto.
Qed.
Lemma protected_binary ctx d A op a b : ProtectedLeaves ctx (AguaL.Binary op a b) d A <->
  ProtectedLeaves ctx a d A /\ ProtectedLeaves ctx b d A.
Proof.
  unfold ProtectedLeaves; cbn [leaves]; split.
  - intro H; split; intros x I o O; apply H with (x:=x); [apply in_or_app; auto|exact O|apply in_or_app; auto|exact O].
  - intros [H J] x I o O; apply in_app_or in I; destruct I; [eapply H|eapply J]; eauto.
Qed.
Lemma inputs_compare ctx l d c a b : Inputs ctx l d (AguaL.CmpW c a b) <->
  Inputs ctx l d a /\ Inputs ctx l d b.
Proof.
  unfold Inputs; cbn [leaves]; split.
  - intro H; split; intros x I v V; apply H; [apply in_or_app; auto|exact V|apply in_or_app; auto|exact V].
  - intros [A B] x I v V; apply in_app_or in I; destruct I; [apply A|apply B]; auto.
Qed.
Lemma protected_compare ctx d A c a b : ProtectedLeaves ctx (AguaL.CmpW c a b) d A <->
  ProtectedLeaves ctx a d A /\ ProtectedLeaves ctx b d A.
Proof.
  unfold ProtectedLeaves; cbn [leaves]; split.
  - intro H; split; intros x I o O; apply H with (x:=x); [apply in_or_app; auto|exact O|apply in_or_app; auto|exact O].
  - intros [H J] x I o O; apply in_app_or in I; destruct I; [eapply H|eapply J]; eauto.
Qed.
Lemma protected_mono A B d o : (forall q,A q -> B q) -> Protected B d o -> Protected A d o.
Proof.
  intros AB P; destruct o as [[r|a]|z]; cbn [Protected] in *; auto.
  destruct P as [S D]; split; [exact S|]. intros i I A0; apply (D i I),AB,A0.
Qed.
Lemma protected_frame A F d t o : Frame F d t -> Protected A d o -> Protected A t o.
Proof.
  intros H P; destruct o as [[r|a]|z]; cbn [Protected] in *; auto.
  destruct P as [S D]; split; [exact S|]. rewrite (addr_stable H S); exact D.
Qed.
Theorem inputs_frame ctx l e d t A : Inputs ctx l d e -> ProtectedLeaves ctx e d A ->
  Frame A d t -> Inputs ctx l t e.
Proof.
  intros I P F x X v V; eapply ready_frame; [apply I; eauto|exact F|].
  intros o O; eapply P; eauto.
Qed.
Theorem protectedLeaves_mono ctx e d A B :
  (forall q,A q -> B q) -> ProtectedLeaves ctx e d B -> ProtectedLeaves ctx e d A.
Proof. intros AB P x X o O; eapply protected_mono; [exact AB|eapply P; eauto]. Qed.
Theorem protectedLeaves_frame ctx e d t A F : Frame F d t ->
  ProtectedLeaves ctx e d A -> ProtectedLeaves ctx e t A.
Proof. intros H P x X o O; eapply protected_frame; [exact H|eapply P; eauto]. Qed.
Lemma binSimple_some_isSimple ctx op b code : binSimple ctx op b=Some code -> isSimple b=true.
Proof.
  intro H; destruct b; try reflexivity;
    destruct op; cbn [binSimple binSimpleGeneral loadBin loadInto simpleOp] in H; discriminate.
Qed.
Lemma binSimple_none_isComplex ctx op b : binSimple ctx op b=None -> isSimple b=false.
Proof.
  intro H; destruct b; try reflexivity; destruct op;
    cbn [binSimple binSimpleGeneral loadBin loadInto simpleOp binDirect aluDirect option_map] in H;
    repeat match type of H with
    | context [if ?b then _ else _]=>destruct b eqn:?
    | context [match allocation ctx ?n with _=>_ end]=>destruct (allocation ctx n) eqn:?
    end; cbn [binDirect aluDirect option_map] in H; try discriminate.
  all: unfold binSimpleGeneral,loadBin,loadInto,simpleOp in H;
    destruct (fitsImm32 w); cbn [binDirect aluDirect option_map] in H; discriminate.
Qed.
Print Assumptions inputs_frame.
End AguaLExprInputs.
