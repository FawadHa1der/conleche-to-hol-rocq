(** The rci_rule record has eleven mandatory stores, in nonascending
    order. A successful run cannot cross the word modulus: if it did,
    one of those stores would use the largest unsigned index, which is
    out of bounds even for the largest physically representable pool.
    No bound on a counter read from ROM is assumed. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLBce AguaLBceFacts AguaLBceLoads AguaLBcePostContract AguaLBcePost
  AguaLErecAllocMeaning AguaCheckerSourceProgram AguaCheckerSourcePart043.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLBcePostContract AguaLBcePost AguaLErecAllocMeaning.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleRoom.

Fixpoint normal c :=
  match c with
  | Skip | Assign _ _ | St64 _ _ _ | Call _ _ _ => true
  | Seq a b | Ite _ a b => normal a && normal b
  | _ => false
  end.
Definition unchanged c := negb (existsb (Nat.eqb 1) (AguaLBce.writes c)).
Definition address (w : word) e :=
  match e with
  | Var x => Nat.eqb x 1 && X64Words.eqb w (W 0)
  | Binary BAdd (Var x) (Const y) => Nat.eqb x 1 && X64Words.eqb w y
  | _ => false
  end.
Fixpoint touches w c :=
  match c with
  | St64 a e _ => Nat.eqb a 136 && address w e
  | Seq a b => touches w a || (normal a && unchanged a && touches w b)
  | _ => false
  end.

Lemma rule_code : lookup AguaCheckerSourceProgram "rci_rule" = Some AguaCheckerSourceFn1384.
Proof. reflexivity. Qed.
Lemma complete :
  forallb (fun j => touches (W (Z.of_nat j)) (body AguaCheckerSourceFn1384)) (seq 0 11) = true.
Proof. vm_compute; reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram W U add X64Words.eqb invoke.

Lemma normal_run p recursor c s sig t :
  normal c = true -> step p recursor c s = Ok (sig,t) -> sig = Normal.
Proof.
  revert s sig t.
  induction c as [|x e|a i e|a i e|c IHc d IHd|b c IHc d IHd|b c IHc|
    |es|xs f args|e|gg e|a tier i e|dest di source si n|dest di source si n|
    x source i e classes|a tier i e];
    intros s sig t Safe Run; cbn [normal] in Safe; try discriminate Safe;
    cbn [step] in Run.
  - inversion Run; reflexivity.
  - destruct (bind_ok Run) as [v [_ R]]. inversion R; reflexivity.
  - destruct (bind_ok Run) as [j [_ Rest]]. destruct (bind_ok Rest) as [v [_ R]].
    destruct (bound j (words (heap s) (tier0 a))); [|discriminate]. inversion R; reflexivity.
  - apply andb_true_iff in Safe as [A B].
    destruct (bind_ok Run) as [[r mid] [One Two]].
    pose proof (IHc _ _ _ A One) as Eq. subst r. exact (IHd _ _ _ B Two).
  - apply andb_true_iff in Safe as [A B].
    destruct (bind_ok Run) as [yes [_ Branch]]. destruct yes;
      [exact (IHc _ _ _ A Branch)|exact (IHd _ _ _ B Branch)].
  - destruct (bind_ok Run) as [vs [_ Rest]]. destruct (bind_ok Rest) as [[rs mid] [_ R]].
    inversion R; reflexivity.
Qed.

Lemma address_run w e s v :
  address w e = true -> evalE e s = Ok v -> v = add (locals s 1) w.
Proof.
  destruct e as [constant|x|op l r|a i|a i|a|a|c l r|data i|g|
    a tier i|a tier|source i|a tier i|a tier i high];
    cbn [address]; try discriminate.
  - intros Safe Run. apply andb_true_iff in Safe as [X Zero].
    apply Nat.eqb_eq in X. apply X64Words.eqb_spec in Zero. subst x w.
    rewrite add_zero. cbn [evalE] in Run. injection Run as Same. symmetry. exact Same.
  - destruct op; try discriminate. destruct l; try discriminate. destruct r; try discriminate.
    intros Safe Run. apply andb_true_iff in Safe as [X Same].
    apply Nat.eqb_eq in X. apply X64Words.eqb_spec in Same. subst.
    cbn [evalE evalBin bind] in Run. injection Run as Eq. symmetry. exact Eq.
Qed.

Lemma access p k w c s sig t :
  touches w c = true ->
  step p (exec p k) c s = Ok (sig,t) ->
  bound (add (locals s 1) w) (words (heap s) (tier0 136)) = true.
Proof.
  revert s sig t.
  induction c as [|x e|a i e|a i e|c IHc d IHd|b c IHc d IHd|b c IHc|
    |es|xs f args|e|gg e|a tier i e|dest di source si n|dest di source si n|
    x source i e classes|a tier i e];
    intros s sig t Safe Run; cbn [touches] in Safe; try discriminate Safe;
    cbn [step] in Run.
  - apply andb_true_iff in Safe as [A Slot]. apply Nat.eqb_eq in A. subst a.
    destruct (bind_ok Run) as [j [Index Rest]]. destruct (bind_ok Rest) as [v [_ R]].
    rewrite (address_run w i s j Slot Index) in R.
    destruct (bound (add (locals s 1) w) (words (heap s) (tier0 136)));
      [reflexivity|discriminate].
  - destruct (bind_ok Run) as [[r mid] [One Two]]. apply orb_true_iff in Safe as [A|B].
    + exact (IHc _ _ _ A One).
    + apply andb_true_iff in B as [Prefix D]. apply andb_true_iff in Prefix as [Flow Stable].
      pose proof (normal_run _ _ _ _ _ _ Flow One) as N. subst r.
      pose proof (@fsound_stepExec p k c s AguaLBce.empty Normal mid One
        (AguaLBceFacts.holds_empty s)) as Post.
      assert (NotWritten : ~ In 1%nat (AguaLBce.writes c)).
      { intro Member. unfold unchanged in Stable. apply negb_true_iff in Stable.
        assert (Hit : existsb (Nat.eqb 1) (AguaLBce.writes c) = true).
        { apply existsb_exists. exists 1%nat. exact (conj Member eq_refl). }
        rewrite Hit in Stable. discriminate. }
      pose proof (IHd mid sig t D Two) as Valid. unfold bound in Valid |- *.
      rewrite (post_locals Post 1%nat NotWritten), (proj2 (post_sizes Post) (tier0 136)) in Valid.
      exact Valid.
Qed.

Theorem room fuel src d s values t :
  PoolSmall (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "rci_rule" [src;d] s = Ok (values,t) ->
  U d + 11 < wordModulus.
Proof.
  intros Small Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ rule_code Call) as (sig & last & Body & _ & _).
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Body.
  destruct (Z_lt_ge_dec (U d + 11) wordModulus) as [Good|Wrap]; [exact Good|].
  exfalso. pose proof (U_range d) as Range.
  set (delta := wordModulus - 1 - U d).
  assert (Width : 0 <= delta < 11) by (unfold delta; lia).
  assert (Inside : In (Z.to_nat delta) (seq 0 11)) by (apply in_seq; lia).
  pose proof complete as All. rewrite forallb_forall in All.
  pose proof (All _ Inside) as Here. rewrite Z2Nat.id in Here by lia.
  pose proof (access AguaCheckerSourceProgram k (W delta) (body AguaCheckerSourceFn1384)
    (State (heap s) (localsInit [src;d])) sig last Here Body) as Valid.
  change (bound (add d (W delta)) (words (heap s) (tier0 136)) = true) in Valid.
  unfold bound in Valid. apply Z.ltb_lt in Valid.
  rewrite add_unsigned, (U_W delta), (Z.mod_small delta wordModulus)
    in Valid by (unfold wordModulus in *; lia).
  rewrite Z.mod_small in Valid by (unfold delta; lia).
  unfold PoolSmall in Small. unfold delta in Valid. lia.
Qed.
End AguaLPendingRuleRoom.
Print Assumptions AguaLPendingRuleRoom.room.
