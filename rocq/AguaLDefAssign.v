(** Exact definite-assignment computation from pinned L/DefAssign.lean.
    The function prologue initializes precisely [needZero], not all locals. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import AguaL.
Import ListNotations AguaL.
Set Implicit Arguments.
Module AguaLDefAssign.
Fixpoint exprRV e : list nat := match e with
| Const _ | Len8 _ | Len64 _ | Glob _ => []
| Var x => [x]
| Binary _ a b | CmpW _ a b | Ld64T _ a b | Ld32T _ a b | Ld32H _ a b _ => exprRV a ++ exprRV b
| Ld8 _ i | Ld64 _ i | Ldc _ i | Len64T _ i | Ld8x8 _ i => exprRV i end.
Definition warrRV a := match a with Plain _ => [] | Tier _ t => exprRV t end.
Fixpoint condRV c := match c with
| Compare _ a b => exprRV a ++ exprRV b
| CAnd p q | COr p q => condRV p ++ condRV q
| CNot p => condRV p end.
Definition contains x D := existsb (Nat.eqb x) D.
Definition rdA D vs R := R ++ filter (fun x => negb (contains x D)) vs.
Definition insV x D := if contains x D then D else x :: D.
Definition meetD (D E : option (list nat)) := match D,E with
| None,E => E | Some D,None => Some D
| Some D,Some E => Some (filter (fun x => contains x E) D) end.
Fixpoint stmtDA s D R : option (list nat) * list nat := match D with
| None => (None,R)
| Some D => match s with
  | Skip => (Some D,R)
  | Assign x e => (Some (insV x D),rdA D (exprRV e) R)
  | St8 _ i e | St64 _ i e => (Some D,rdA D (exprRV i ++ exprRV e) R)
  | Seq a b => let '(D1,R1) := stmtDA a (Some D) R in stmtDA b D1 R1
  | Ite c a b => let '(D1,R1) := stmtDA a (Some D) (rdA D (condRV c) R) in
      let '(D2,R2) := stmtDA b (Some D) R1 in (meetD D1 D2,R2)
  | While c a => (Some D,snd (stmtDA a (Some D) (rdA D (condRV c) R)))
  | Break => (None,R)
  | Return es => (None,rdA D (flat_map exprRV es) R)
  | Call xs _ args => (Some (xs ++ D),rdA D (flat_map exprRV args) R)
  | Stop e => (None,rdA D (exprRV e) R)
  | GSet _ e => (Some D,rdA D (exprRV e) R)
  | St64T _ t i e | St32T _ t i e => (Some D,rdA D ((exprRV t ++ exprRV i) ++ exprRV e) R)
  | Copy64 d di a si n => (Some D,rdA D ((((warrRV d ++ exprRV di) ++ warrRV a) ++ exprRV si) ++ exprRV n) R)
  | Copy8W d di _ si n => (Some D,rdA D (((warrRV d ++ exprRV di) ++ exprRV si) ++ exprRV n) R)
  | Scan8 x _ i e _ => (Some (insV x D),rdA D (exprRV i ++ exprRV e) R)
  end
end.
Definition needZero np s := snd (stmtDA s (Some (seq 0 np)) []).
Lemma contains_spec x D : contains x D = true <-> In x D.
Proof.
  unfold contains; rewrite existsb_exists. split.
  - intros [y [Y E]]. apply Nat.eqb_eq in E; subst; exact Y.
  - intro H; exists x; split; [exact H|apply Nat.eqb_refl].
Qed.
Lemma contains_false x D : contains x D = false <-> ~ In x D.
Proof. rewrite <- contains_spec. destruct (contains x D); intuition discriminate. Qed.
Lemma insV_spec x D y : In y (insV x D) <-> y=x \/ In y D.
Proof.
  unfold insV; destruct (contains x D) eqn:E; simpl.
  - apply contains_spec in E; split; [auto|intros [->|H]; assumption].
  - intuition congruence.
Qed.
Lemma rdA_spec D vs R x : In x (rdA D vs R) <-> In x R \/ (In x vs /\ ~ In x D).
Proof. unfold rdA; rewrite in_app_iff, filter_In, Bool.negb_true_iff, contains_false; reflexivity. Qed.
Lemma stmtDA_none s R : stmtDA s None R = (None,R).
Proof. destruct s; reflexivity. Qed.
Lemma reads_grow s D R x : In x R -> In x (snd (stmtDA s D R)).
Proof.
  revert D R; induction s; intros [D|] R H; try (rewrite stmtDA_none; exact H);
    cbn [stmtDA]; try exact H; try (apply rdA_spec; auto).
  - destruct (stmtDA s1 (Some D) R) as [D1 R1] eqn:E.
    apply IHs2. specialize (IHs1 (Some D) R H); rewrite E in IHs1; exact IHs1.
  - destruct (stmtDA s1 (Some D) (rdA D (condRV c) R)) as [D1 R1] eqn:E1.
    destruct (stmtDA s2 (Some D) R1) as [D2 R2] eqn:E2; cbn.
    assert (H0: In x (rdA D (condRV c) R)) by (apply rdA_spec; auto).
    specialize (IHs1 (Some D) _ H0); rewrite E1 in IHs1; cbn in IHs1.
    specialize (IHs2 (Some D) _ IHs1); rewrite E2 in IHs2; exact IHs2.
  - apply IHs; apply rdA_spec; auto.
Qed.
Lemma definitions_grow s D R E : fst (stmtDA s (Some D) R)=Some E ->
  forall x, In x D -> In x E.
Proof.
  revert D R E; induction s; intros D R E H x X; cbn [stmtDA] in H;
    try (inversion H; subst; exact X); try discriminate;
    try (inversion H; subst; apply insV_spec; auto).
  - destruct (stmtDA s1 (Some D) R) as [D1 R1] eqn:A.
    destruct D1 as [D1|]; [|rewrite stmtDA_none in H; discriminate].
    apply (IHs2 D1 R1 E H x). apply (IHs1 D R D1); [rewrite A; reflexivity|exact X].
  - destruct (stmtDA s1 (Some D) (rdA D (condRV c) R)) as [D1 R1] eqn:A.
    destruct (stmtDA s2 (Some D) R1) as [D2 R2] eqn:B; cbn in H.
    destruct D1 as [D1|],D2 as [D2|]; cbn [meetD] in H; inversion H; subst.
    + apply filter_In; split.
      * apply (IHs1 D (rdA D (condRV c) R) D1); [rewrite A; reflexivity|exact X].
      * apply contains_spec; apply (IHs2 D R1 D2); [rewrite B; reflexivity|exact X].
    + apply (IHs1 D (rdA D (condRV c) R) E); [rewrite A; reflexivity|exact X].
    + apply (IHs2 D R1 E); [rewrite B; reflexivity|exact X].
  - inversion H; subst; apply in_or_app; auto.
Qed.
End AguaLDefAssign.
