(** Finite representation requirements for all fifteen source expressions.
    Leaves observe one operand; array expressions observe their source arrays.
    The frame theorem proves these facts survive disjoint temporary writes. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Frames AguaL AguaLCompilerLeaf AguaLOperands
  AguaLLeafObservation AguaLCompileExpr AguaLHeapView AguaLTier AguaLExprInputs.
Import ListNotations X64Words X64 X64Frames AguaLCompilerLeaf AguaLOperands
  AguaLLeafObservation AguaLCompileExpr AguaLHeapView AguaLTier AguaLExprInputs.
Set Implicit Arguments.
Module AguaLExprFacts.
Definition LeafFacts ctx l d e := forall v,AguaL.evalE e l=AguaL.Ok v -> Ready (leafContext ctx) e d v.
Definition LeafSafe ctx d e A := forall o,leafOperand (leafContext ctx) e=Some o -> Protected A d o.
Definition SelectedFacts ctx w l d a t := match AguaL.evalE t l with
  | AguaL.Ok u=>WordFacts ctx w l d (AguaL.tierA a u) | AguaL.Error _=>True end.
Definition SelectedSafe ctx w l d a t A := match AguaL.evalE t l with
  | AguaL.Ok u=>WordSafe ctx w l d (AguaL.tierA a u) A | AguaL.Error _=>True end.
Fixpoint Facts ctx w l d e : Prop := match e with
  | AguaL.Binary _ a b | AguaL.CmpW _ a b=>Facts ctx w l d a /\ Facts ctx w l d b
  | AguaL.Ld8 a i=>Facts ctx w l d i /\ ByteFacts ctx w l d a
  | AguaL.Ld64 a i=>Facts ctx w l d i /\ WordFacts ctx w l d (AguaL.tier0 a)
  | AguaL.Ldc xs i=>Facts ctx w l d i /\ RomFacts ctx d xs
  | AguaL.Ld64T a t i | AguaL.Ld32T a t i | AguaL.Ld32H a t i _=>
    Facts ctx w l d t /\ Facts ctx w l d i /\ SelectedFacts ctx w l d a t
  | AguaL.Len64T a t=>Facts ctx w l d t /\ SelectedFacts ctx w l d a t
  | AguaL.Ld8x8 s i=>Facts ctx w l d i /\ SourceFacts ctx w l d s
  | _=>LeafFacts ctx l d e end.
Fixpoint Safe ctx w l d e A : Prop := match e with
  | AguaL.Binary _ a b | AguaL.CmpW _ a b=>Safe ctx w l d a A /\ Safe ctx w l d b A
  | AguaL.Ld8 a i=>Safe ctx w l d i A /\ ByteSafe ctx w l d a A
  | AguaL.Ld64 a i=>Safe ctx w l d i A /\ WordSafe ctx w l d (AguaL.tier0 a) A
  | AguaL.Ldc xs i=>Safe ctx w l d i A /\ RomSafe ctx d xs A
  | AguaL.Ld64T a t i | AguaL.Ld32T a t i | AguaL.Ld32H a t i _=>
    Safe ctx w l d t A /\ Safe ctx w l d i A /\ SelectedSafe ctx w l d a t A
  | AguaL.Len64T a t=>Safe ctx w l d t A /\ SelectedSafe ctx w l d a t A
  | AguaL.Ld8x8 s i=>Safe ctx w l d i A /\ SourceSafe ctx w l d s A
  | _=>LeafSafe ctx d e A end.
Fixpoint Layouts ctx e : Prop := match e with
  | AguaL.Binary _ a b | AguaL.CmpW _ a b=>Layouts ctx a /\ Layouts ctx b
  | AguaL.Ld8 _ i | AguaL.Ld64 _ i | AguaL.Ldc _ i | AguaL.Ld8x8 _ i=>Layouts ctx i
  | AguaL.Ld64T a t i | AguaL.Ld32H a t i _=>Layouts ctx t /\ Layouts ctx i /\ TierLayout ctx a
  | AguaL.Len64T a t=>Layouts ctx t /\ TierLayout ctx a
  | AguaL.Ld32T a t i=>Layouts ctx t /\ Layouts ctx i /\
    (if isT ctx t then TierLayout ctx a else match t with AguaL.Const _=>True | _=>TierLayout ctx a end)
  | _=>True end.
Lemma leafFacts_frame ctx l d t e A : LeafFacts ctx l d e -> LeafSafe ctx d e A ->
  Frame A d t -> LeafFacts ctx l t e.
Proof. intros F S R v V; eapply ready_frame; [apply F,V|exact R|exact S]. Qed.
Lemma selectedFacts_frame ctx w l d t a e A : SelectedFacts ctx w l d a e -> SelectedSafe ctx w l d a e A ->
  Frame A d t -> SelectedFacts ctx w l t a e.
Proof. unfold SelectedFacts,SelectedSafe; destruct (AguaL.evalE e l); [apply wordFacts_frame|auto]. Qed.
Theorem facts_frame ctx w l e d t A : Facts ctx w l d e -> Safe ctx w l d e A ->
  Frame A d t -> Facts ctx w l t e.
Proof.
  revert d t A; induction e; intros d t A F S R; cbn [Facts Safe] in *;
    try (eapply leafFacts_frame; eauto);
    intuition (eauto using byteFacts_frame,wordFacts_frame,romFacts_frame,sourceFacts_frame,selectedFacts_frame).
Qed.
Lemma leafSafe_frame ctx d t e A F : Frame F d t -> LeafSafe ctx d e A -> LeafSafe ctx t e A.
Proof. intros R S o O; eapply protected_frame; [exact R|apply S,O]. Qed.
Lemma selectedSafe_frame ctx w l d t a e A F : Frame F d t -> SelectedSafe ctx w l d a e A -> SelectedSafe ctx w l t a e A.
Proof. unfold SelectedSafe; destruct (AguaL.evalE e l); [apply wordSafe_frame|auto]. Qed.
Theorem safe_frame ctx w l e d t A F : Safe ctx w l d e A -> Frame F d t -> Safe ctx w l t e A.
Proof.
  revert d t A F; induction e; intros d t A F S R; cbn [Safe] in *;
    try (eapply leafSafe_frame; eauto);
    intuition (eauto using byteSafe_frame,wordSafe_frame,romSafe_frame,sourceSafe_frame,selectedSafe_frame).
Qed.
Lemma byteSafe_mono ctx w l d a A B : (forall q,A q -> B q) -> ByteSafe ctx w l d a B -> ByteSafe ctx w l d a A.
Proof.
  intros AB [L [Base Data]]; repeat split.
  - intros i I Q; apply (L i I),AB,Q.
  - intros i I Q; apply (Base i I),AB,Q.
  - intros i I Q; apply (Data i I),AB,Q.
Qed.
Lemma wordSafe_mono ctx w l d a A B : (forall q,A q -> B q) -> WordSafe ctx w l d a B -> WordSafe ctx w l d a A.
Proof.
  intros AB [L [Half [Base Data]]]; repeat split.
  - intros i I Q; apply (L i I),AB,Q.
  - intros i I Q; apply (Half i I),AB,Q.
  - intros i I Q; apply (Base i I),AB,Q.
  - intros j J i I Q; apply (Data j J i I),AB,Q.
Qed.
Lemma romSafe_mono ctx d xs A B : (forall q,A q -> B q) -> RomSafe ctx d xs B -> RomSafe ctx d xs A.
Proof. intros AB S i I Q; apply (S i I),AB,Q. Qed.
Lemma sourceSafe_mono ctx w l d s A B : (forall q,A q -> B q) -> SourceSafe ctx w l d s B -> SourceSafe ctx w l d s A.
Proof. destruct s; [apply byteSafe_mono|apply romSafe_mono]. Qed.
Lemma selectedSafe_mono ctx w l d a e A B : (forall q,A q -> B q) -> SelectedSafe ctx w l d a e B -> SelectedSafe ctx w l d a e A.
Proof. unfold SelectedSafe; destruct (AguaL.evalE e l); [apply wordSafe_mono|auto]. Qed.
Theorem safe_mono ctx w l d e A B : (forall q,A q -> B q) -> Safe ctx w l d e B -> Safe ctx w l d e A.
Proof.
  intros AB; revert A B AB; induction e; intros A B AB S; cbn [Safe] in *;
    try (intros o O; eapply protected_mono; [exact AB|apply S,O]);
    intuition (eauto using byteSafe_mono,wordSafe_mono,romSafe_mono,sourceSafe_mono,selectedSafe_mono).
Qed.
Theorem facts_inputs ctx w l d e : Facts ctx w l d e -> Inputs (leafContext ctx) l d e.
Proof.
  induction e; cbn [Facts]; intro F; unfold Inputs; cbn [leaves]; intros x X v V;
    try (destruct X as [E|E]; [subst x; apply F,V|contradiction]);
    try (apply in_app_or in X); intuition (eauto).
Qed.
Theorem safe_protects_leaves ctx w l d e A : Safe ctx w l d e A -> ProtectedLeaves (leafContext ctx) e d A.
Proof.
  induction e; cbn [Safe]; intro S; unfold ProtectedLeaves; cbn [leaves]; intros x X o O;
    try (destruct X as [E|E]; [subst x; apply S,O|contradiction]);
    try (apply in_app_or in X); intuition (eauto).
Qed.
Print Assumptions facts_frame.
End AguaLExprFacts.
