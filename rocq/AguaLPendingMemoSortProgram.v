(** Decompose the actual ilpl_put body into its control-flow regions.
    The checker comparison below verifies the full statement equality. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaCheckerSourceProgram AguaCheckerSourcePart022.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingMemoSortProgram.
Local Notation P := AguaCheckerSourceProgram.
Definition probe :=
  (Seq (Assign 4 (Binary BMul (Var 11) (Const (W 11400714819323198485))))
  (Seq (Assign 4 (Binary BMul (Binary BAdd (Var 4) (Var 10)) (Const (W 11400714819323198485))))
  (Seq (Assign 4 (Binary BMulHi (Var 4) (Var 8)))
  (Seq (Assign 9 (Const (W 0)))
  (Seq (While (CAnd (Compare Ult (Var 9) (Var 8)) (Compare Eq (Ld64 53 (Binary BMul (Binary BAdd (Var 7) (Var 4)) (Const (W 4)))) (Var 6)))
  (Seq (Ite (CAnd (Compare Eq (Ld64 53 (Binary BAdd (Binary BMul (Binary BAdd (Var 7) (Var 4)) (Const (W 4))) (Const (W 1)))) (Var 10)) (Compare Eq (Ld64 53 (Binary BAdd (Binary BMul (Binary BAdd (Var 7) (Var 4)) (Const (W 4))) (Const (W 2)))) (Var 11))) (Stop (Const (W 0))) Skip)
  (Seq (Assign 4 (Binary BMul (Binary BAdd (Var 4) (Const (W 1))) (CmpW Ult (Binary BAdd (Var 4) (Const (W 1))) (Var 8)))) (Assign 9 (Binary BAdd (Var 9) (Const (W 1)))))))
  (Seq (Ite (Compare Ule (Var 8) (Var 9)) (Stop (Const (W 0))) Skip) (Assign 4 (Binary BAdd (Var 7) (Var 4))))))))).
Definition copy :=
  (Seq (Assign 10 (Ld64 53 (Binary BAdd (Binary BMul (Var 3) (Const (W 4))) (Const (W 1)))))
  (Seq (Assign 11 (Ld64 53 (Binary BAdd (Binary BMul (Var 3) (Const (W 4))) (Const (W 2)))))
  (Seq (Assign 12 (Ld64 53 (Binary BAdd (Binary BMul (Var 3) (Const (W 4))) (Const (W 3)))))
  (Seq probe
  (Seq (St64 53 (Binary BMul (Var 4) (Const (W 4))) (Var 6))
  (Seq (St64 53 (Binary BAdd (Binary BMul (Var 4) (Const (W 4))) (Const (W 1))) (Var 10))
  (Seq (St64 53 (Binary BAdd (Binary BMul (Var 4) (Const (W 4))) (Const (W 2))) (Var 11))
  (Seq (St64 53 (Binary BAdd (Binary BMul (Var 4) (Const (W 4))) (Const (W 3))) (Var 12)) (Assign 5 (Binary BAdd (Var 5) (Const (W 1)))))))))))).
Definition scan :=
  (Seq (Ite (CAnd (Compare Eq (Ld64 53 (Binary BMul (Var 3) (Const (W 4)))) (Var 6)) (Compare Ne (Ld64 53 (Binary BAdd (Binary BMul (Var 3) (Const (W 4))) (Const (W 1)))) (Const (W 18446744073709551615)))) copy Skip) (Assign 3 (Binary BAdd (Var 3) (Const (W 1))))).
Definition move := (While (Compare Ult (Var 3) (Var 7)) scan).
Definition publish :=
  (Seq (St64 53 (Const (W 0)) (Var 6))
  (Seq (St64 53 (Const (W 1)) (Var 7))
  (Seq (St64 53 (Const (W 2)) (Var 8))
  (Seq (St64 1 (Const (W 57)) (Var 5))
  (Seq (Assign 10 (Var 0))
  (Seq (Assign 11 (Var 1)) probe)))))).
Definition resize :=
  (Seq (Assign 3 (Var 7))
  (Seq (Assign 7 (Binary BAdd (Var 7) (Var 8)))
  (Seq (Assign 8 (Binary BMul (Var 8) (Const (W 2))))
  (Seq (Ite (Compare Eq (Var 8) (Const (W 0))) (Stop (Const (W 0))) Skip)
  (Seq (Ite (Compare Ult (Binary BShr (Len64 53) (Const (W 2))) (Binary BAdd (Var 7) (Var 8))) (Stop (Const (W 0))) Skip)
  (Seq (Assign 5 (Const (W 0)))
  (Seq move publish))))))).
Definition reserve := (Ite (Compare Ult (Binary BMul (Var 8) (Const (W 3))) (Binary BMul (Binary BAdd (Var 5) (Const (W 1))) (Const (W 4)))) resize Skip).
Definition insert :=
  (Seq (Assign 3 (Binary BMul (Var 4) (Const (W 4))))
  (Seq (St64 53 (Var 3) (Var 6))
  (Seq (St64 53 (Binary BAdd (Var 3) (Const (W 1))) (Var 0))
  (Seq (St64 53 (Binary BAdd (Var 3) (Const (W 2))) (Var 1)) (St64 1 (Const (W 57)) (Binary BAdd (Var 5) (Const (W 1)))))))).
Definition region := (Ite (Compare Eq (Ld64 53 (Const (W 0))) (Var 6))
  (Seq (Assign 7 (Ld64 53 (Const (W 1)))) (Assign 8 (Ld64 53 (Const (W 2)))))
  (Seq (Assign 7 (Const (W 1)))
  (Seq (Assign 8 (Binary BShr (Len64 53) (Const (W 2)))) (Ite (Compare Ult (Const (W 16384)) (Var 8)) (Assign 8 (Const (W 16384))) (Assign 8 (Binary BSub (Var 8) (CmpW Ult (Const (W 0)) (Var 8)))))))).
Definition prepare :=
  (Seq (Assign 5 (Ld64 1 (Const (W 57))))
  (Seq (Assign 6 (Binary BAdd (Ld64 1 (Const (W 56))) (Const (W 1))))
  (Seq region
  (Seq reserve insert)))).
Definition before := (Ite (Compare Eq (Var 3) (Const (W 0))) prepare Skip).
Definition save :=
  (Seq (St64 53 (Binary BAdd (Binary BMul (Var 4) (Const (W 4))) (Const (W 3))) (Var 2)) (Return [ (Const (W 0)) ])).
Definition put :=
  (Seq before save).

Lemma code : lookup P "ilpl_put" = Some (FunDecl 5 13 put).
Proof. change (lookup P "ilpl_put" = Some AguaCheckerSourceFn0720). reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U add mul ld64 run invoke X64Words.eqb.
Definition runs k c s t := step P (exec P k) c s = Ok (Normal,t).
Lemma seq k a b s t : runs k (Seq a b) s t -> exists u, runs k a s u /\ runs k b u t.
Proof.
  unfold runs. intro Run. cbn [step] in Run.
  destruct (bind_ok Run) as [[flag u] [First Next]].
  destruct flag;[exists u;exact (conj First Next)|discriminate|discriminate].
Qed.
Lemma assign k x e s u : runs k (Assign x e) s u ->
  exists v, evalE e s = Ok v /\ u = setLoc s x v.
Proof.
  unfold runs. intro Run. cbn [step] in Run.
  destruct (bind_ok Run) as [v [Read Done]]. injection Done as Eq.
  exists v. exact (conj Read (eq_sym Eq)).
Qed.
Lemma store k a i e s u : runs k (St64 a i e) s u ->
  exists j v, evalE i s = Ok j /\ evalE e s = Ok v /\
  bound j (words (heap s) (tier0 a)) = true /\ u = setHeap s (set64 (heap s) (tier0 a) j v).
Proof.
  unfold runs. intro Run. cbn [step] in Run.
  destruct (bind_ok Run) as [j [Index Next]]. destruct (bind_ok Next) as [v [Value Done]].
  destruct (bound j (words (heap s) (tier0 a))) eqn:InBounds;[|discriminate].
  injection Done as Eq. exists j,v. exact (conj Index (conj Value (conj InBounds (eq_sym Eq)))).
Qed.
Lemma choose k test c s t : runs k (Ite test c Skip) s t ->
  (evalC test s = Ok true /\ runs k c s t) \/ (evalC test s = Ok false /\ t = s).
Proof.
  unfold runs. intro Run. cbn [step] in Run.
  destruct (evalC test s) as [[|]|err];cbn [bind] in Run;[left;exact (conj eq_refl Run)| |discriminate].
  injection Run as Eq. right. exact (conj eq_refl (eq_sym Eq)).
Qed.
Lemma guard k test reason s t : runs k (Ite test (Stop (Const reason)) Skip) s t ->
  evalC test s = Ok false /\ t = s.
Proof.
  intro Run. destruct (choose _ _ _ _ _ Run) as [[_ Bad]|Ok];[|exact Ok].
  unfold runs in Bad. cbn [step evalE bind] in Bad. discriminate.
Qed.
Fixpoint simple (allowed:nat -> bool) c := match c with
  | Assign j _ => allowed j
  | Seq a b | Ite _ a b => simple allowed a && simple allowed b
  | While _ a => simple allowed a
  | Skip | Stop _ => true
  | _ => false
  end.
Definition Same (allowed:nat -> bool) s t := heap t = heap s /\
  forall x, allowed x = false -> locals t x = locals s x.
Lemma trans a s t u : Same a s t -> Same a t u -> Same a s u.
Proof.
  intros [A B] [C D]. split;[now rewrite C|]. intros x Clear. rewrite (D x Clear). exact (B x Clear).
Qed.
Lemma simple_run k allowed c s r t :
  simple allowed c = true -> step P (exec P k) c s = Ok (r,t) ->
  r = Normal /\ Same allowed s t.
Proof.
  revert c s r t. induction k as [|k IH];intro c;
  induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e];
    intros s r t Safe Run;cbn [simple] in Safe;try discriminate Safe;cbn [step] in Run;
    try (injection Run as Flag Last;subst r t;split;[reflexivity|split;[reflexivity|intros;reflexivity]]);
    try (destruct (bind_ok Run) as [v [_ End]];discriminate End).
  all: try (destruct (bind_ok Run) as [v [_ End]]; injection End as Flag Last; subst r t;
    split;[reflexivity|split;[reflexivity|]];intros i Clear;cbn [setLoc locals];
    destruct (Nat.eqb i x) eqn:Eq;[apply Nat.eqb_eq in Eq;subst i;congruence|reflexivity]).
  all: try (apply andb_true_iff in Safe as [L R];destruct (bind_ok Run) as [[flag u] [First Rest]];
    destruct (IHa _ _ _ L First) as [Eq Before];subst flag;
    destruct (IHb _ _ _ R Rest) as [Eq After];exact (conj Eq (trans _ _ _ _ Before After))).
  all: try (apply andb_true_iff in Safe as [L R];destruct (bind_ok Run) as [flag [Test Rest]];
    destruct flag;[exact (IHa _ _ _ L Rest)|exact (IHb _ _ _ R Rest)]).
  all: destruct (bind_ok Run) as [flag [Guard Rest]];destruct flag;
    [destruct (bind_ok Rest) as [[sig u] [Body More]];destruct (IHa _ _ _ Safe Body) as [Eq Before];
     subst sig
    |injection Rest as Eq Last;subst r t;split;[reflexivity|split;[reflexivity|intros;reflexivity]]].
  - change (exec P 0 (While test a) u = Ok (r,t)) in More. discriminate.
  - change (exec P (Datatypes.S k) (While test a) u = Ok (r,t)) in More.
    rewrite exec_unroll in More. destruct (IH (While test a) _ _ _ Safe More) as [Eq After].
    exact (conj Eq (trans _ _ _ _ Before After)).
Qed.
Fixpoint falls c := match c with
  | Assign _ _ | Skip | Stop _ | St64 _ _ _ => true
  | Seq a b | Ite _ a b => falls a && falls b
  | While _ a => falls a
  | _ => false
  end.
Lemma normal k c s r t :
  falls c = true -> step P (exec P k) c s = Ok (r,t) -> r = Normal.
Proof.
  revert c s r t. induction k as [|k IH];intro c;
  induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e];
    intros s r t Safe Run;cbn [falls] in Safe;try discriminate Safe;cbn [step] in Run;
    try (injection Run as Flag Last;exact (eq_sym Flag));
    try (destruct (bind_ok Run) as [v [_ End]];discriminate End);
    try (destruct (bind_ok Run) as [v [_ End]];injection End as Flag Last;exact (eq_sym Flag)).
  all: try (destruct (bind_ok Run) as [index [_ Rest]];destruct (bind_ok Rest) as [v [_ End]];
    destruct (bound index (words (heap s) (tier0 a)));[injection End as Flag Last;exact (eq_sym Flag)|discriminate]).
  all: try (apply andb_true_iff in Safe as [L R];destruct (bind_ok Run) as [[flag u] [First Rest]];
    pose proof (IHa _ _ _ L First) as Eq;subst flag;exact (IHb _ _ _ R Rest)).
  all: try (apply andb_true_iff in Safe as [L R];destruct (bind_ok Run) as [flag [Test Rest]];
    destruct flag;[exact (IHa _ _ _ L Rest)|exact (IHb _ _ _ R Rest)]).
  all: destruct (bind_ok Run) as [flag [Guard Rest]];destruct flag;
    [destruct (bind_ok Rest) as [[sig u] [Body More]];pose proof (IHa _ _ _ Safe Body) as Eq;subst sig
    |injection Rest as Eq Last;exact (eq_sym Eq)].
  - change (exec P 0 (While test a) u = Ok (r,t)) in More. discriminate.
  - change (exec P (Datatypes.S k) (While test a) u = Ok (r,t)) in More.
    rewrite exec_unroll in More. exact (IH (While test a) _ _ _ Safe More).
Qed.
Definition probe_vars i := Nat.eqb i 4 || Nat.eqb i 9.
Definition region_vars i := Nat.eqb i 7 || Nat.eqb i 8.
Lemma search k s t : runs k probe s t -> Same probe_vars s t.
Proof. intro Run. exact (proj2 (simple_run k probe_vars probe s _ t eq_refl Run)). Qed.
Lemma read_region k s t : runs k region s t -> Same region_vars s t.
Proof. intro Run. exact (proj2 (simple_run k region_vars region s _ t eq_refl Run)). Qed.
End AguaLPendingMemoSortProgram.
Print Assumptions AguaLPendingMemoSortProgram.search.
