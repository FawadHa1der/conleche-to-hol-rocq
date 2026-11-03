(** Partial local initialization is sufficient for the complete source run.
    The hypotheses match the prologue: parameters are copied, and only the
    non-parameter locals selected by [needZero] are zeroed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLDefAssign AguaLDefAssignAgreement AguaLDefAssignSemantics.
Import ListNotations X64Words AguaL AguaLDefAssign AguaLDefAssignAgreement AguaLDefAssignSemantics.
Set Implicit Arguments.
Open Scope nat_scope.
Module AguaLDefAssignEntry.
Fixpoint stmtRV s : list nat := match s with
| Skip | Break => []
| Assign _ e | Stop e | GSet _ e => exprRV e
| St8 _ i e | St64 _ i e | Scan8 _ _ i e _ => exprRV i ++ exprRV e
| Seq a b => stmtRV a ++ stmtRV b
| Ite c a b => condRV c ++ stmtRV a ++ stmtRV b
| While c a => condRV c ++ stmtRV a
| Return es | Call _ _ es => flat_map exprRV es
| St64T _ t i e | St32T _ t i e => (exprRV t ++ exprRV i) ++ exprRV e
| Copy64 d di a si n => (((warrRV d ++ exprRV di) ++ warrRV a) ++ exprRV si) ++ exprRV n
| Copy8W d di _ si n => ((warrRV d ++ exprRV di) ++ exprRV si) ++ exprRV n
end.
Lemma analysis_reads s D R x : In x (snd (stmtDA s D R)) -> In x R \/ In x (stmtRV s).
Proof.
  revert D R; induction s; intros [D|] R H; try (rewrite stmtDA_none in H; auto);
    cbn [stmtDA snd] in H; cbn [stmtRV]; try tauto;
    try (apply rdA_spec in H; tauto).
  - destruct (stmtDA s1 (Some D) R) as [D1 R1] eqn:E.
    apply IHs2 in H; destruct H as [H|H]; [|right; apply in_or_app; auto].
    assert (H1: In x (snd (stmtDA s1 (Some D) R))) by (rewrite E; exact H).
    apply IHs1 in H1; destruct H1; [auto|right; apply in_or_app; auto].
  - destruct (stmtDA s1 (Some D) (rdA D (condRV c) R)) as [D1 R1] eqn:E1.
    destruct (stmtDA s2 (Some D) R1) as [D2 R2] eqn:E2; cbn in H.
    assert (H2: In x (snd (stmtDA s2 (Some D) R1))) by (rewrite E2; exact H).
    apply IHs2 in H2; destruct H2 as [H2|H2]; [|right; apply in_or_app; right; apply in_or_app; auto].
    assert (H1: In x (snd (stmtDA s1 (Some D) (rdA D (condRV c) R)))) by (rewrite E1; exact H2).
    apply IHs1 in H1; destruct H1 as [H1|H1].
    + apply rdA_spec in H1; destruct H1 as [H1|[H1 _]]; [auto|right; apply in_or_app; auto].
    + right; apply in_or_app; right; apply in_or_app; auto.
  - apply IHs in H; destruct H as [H|H]; [apply rdA_spec in H|]; rewrite in_app_iff; tauto.
Qed.
Lemma needZero_bound np s nl : (forall x, In x (stmtRV s) -> x<nl) ->
  forall x, In x (needZero np s) -> x<nl.
Proof. intros Bound x X; unfold needZero in X; apply analysis_reads in X; destruct X; [contradiction|auto]. Qed.
Definition Initialized np nl c vs m s :=
  heap s=m /\
  (forall x, x<np -> locals s x=localsInit vs x) /\
  (forall x, In x (needZero np c) -> np<=x -> x<nl -> locals s x=W 0%Z).
Lemma initialized_agrees np nl c vs m s : length vs<=np ->
  (forall x, In x (stmtRV c) -> x<nl) -> Initialized np nl c vs m s ->
  Agree (fun x=>In x (needZero np c)) (seq 0 np) (State m (localsInit vs)) s.
Proof.
  intros Len Bound [M [Params Zeros]]; split; [cbn; symmetry; exact M|].
  intros x X; cbn [locals]. destruct (Nat.lt_ge_cases x np) as [P|P].
  - symmetry; apply Params; exact P.
  - destruct X as [X|X]; [apply in_seq in X; lia|].
    rewrite (Zeros x X P (@needZero_bound np c nl Bound x X)).
    unfold localsInit; apply nth_overflow; lia.
Qed.
Theorem initialized_exec p n np nl c vs m s : length vs<=np ->
  (forall x, In x (stmtRV c) -> x<nl) -> Initialized np nl c vs m s ->
  Related (Post (fun x=>In x (needZero np c)) (seq 0 np)
    (fst (stmtDA c (Some (seq 0 np)) [])))
    (exec p n c (State m (localsInit vs))) (exec p n c s).
Proof.
  intros Len Bound I; apply exec_agreement.
  - intros x X; exact X.
  - eapply initialized_agrees; eauto.
Qed.
Theorem initialized_exec_success p n np nl c vs m s r t : length vs<=np ->
  (forall x, In x (stmtRV c) -> x<nl) -> Initialized np nl c vs m s ->
  exec p n c (State m (localsInit vs))=Ok (r,t) ->
  exists u, exec p n c s=Ok (r,u) /\ heap t=heap u.
Proof.
  intros Len Bound I E; pose proof (@initialized_exec p n np nl c vs m s Len Bound I) as H.
  rewrite E in H; destruct (exec p n c s) as [[r' u]|err] eqn:F; [|contradiction].
  destruct H as [-> [[M L] P]]; exists u; auto.
Qed.
Theorem initialized_exec_error p n np nl c vs m s err : length vs<=np ->
  (forall x, In x (stmtRV c) -> x<nl) -> Initialized np nl c vs m s ->
  exec p n c (State m (localsInit vs))=Error err -> exec p n c s=Error err.
Proof.
  intros Len Bound I E; pose proof (@initialized_exec p n np nl c vs m s Len Bound I) as H.
  rewrite E in H; destruct (exec p n c s) as [[r u]|err'] eqn:F; [contradiction|].
  cbn [Related] in H; subst; reflexivity.
Qed.
End AguaLDefAssignEntry.
