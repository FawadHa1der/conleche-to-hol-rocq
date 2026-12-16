(** The eight ordinary binary wrappers use a saved base and the returned
    arithmetic width. The power wrapper takes both values from nat_pow.
    Other writers need no local premise except the two cases where an
    operand can be returned directly. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPool AguaLArenaSlots
  AguaLArenaPromotionList AguaLFrontIdGet AguaLPendingScratchPool AguaLPendingHighRows
  AguaCheckerSourceProgram AguaLPendingPinGuarded AguaLPendingHighMath AguaLPendingTailMul
  AguaLPendingTailShift AguaLPendingTailPow AguaLPendingLiteralDiv
  AguaLPendingLiteralGcd AguaLPendingWorkerPoolCursor.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPool AguaLArenaSlots
  AguaLArenaPromotionList AguaLFrontIdGet AguaLPendingScratchPool AguaLPendingHighRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingLiteralWrappers.
Local Notation P := AguaCheckerSourceProgram.

Module B := AguaLPendingPinGuarded.
Module M := AguaLPendingHighMath.
Module D := AguaLPendingLiteralDiv.
Module G := AguaLPendingLiteralGcd.
Module A := AguaLPendingTailMul.
Module S := AguaLPendingTailShift.
Module C := AguaLPendingWorkerPoolCursor.

Definition Guard f m vs := f = "intern_lit" ->
  Inside m (hd (W 0) vs) (hd (W 0) (tl vs)).
Lemma other f m vs : String.eqb f "intern_lit" = false -> Guard f m vs.
Proof. intros No Same. subst f. discriminate. Qed.
Definition plain := B.plain "intern_lit".
Definition Scoped := B.Scope Guard "intern_lit".
Lemma usual k c s : plain c = true -> Scoped k c s.
Proof. exact (B.usual Guard "intern_lit" other k c s). Qed.
Lemma literal k outputs args s :
  (forall vs, evalArgs args s = Ok vs -> Inside (heap s) (hd (W 0) vs) (hd (W 0) (tl vs))) ->
  Scoped k (Call outputs "intern_lit" args) s.
Proof. intros Valid vs Values _. exact (Valid _ Values). Qed.
Definition binary f := M.limb f || existsb (String.eqb f) ["nat_mul";"nat_shl";"nat_shr"].
Local Opaque AguaCheckerSourceProgram exec invoke run W U ld64.
Lemma result f k a b c d m vs t :
  binary f = true -> run P k f [a;b;c;d] m = Ok (vs,t) ->
  Upper m -> High m -> Inside t (poolTop m) (hd (W 0) vs).
Proof.
  intros Known Call Small Hot. assert (End : A.Exact m vs t).
  { unfold binary in Known. apply orb_true_iff in Known as [Limb|Remaining].
    - assert (Arity : List.length [a;b;c;d] = M.Sites.arity f).
      { unfold M.limb in Limb. apply existsb_exists in Limb as [g [Names Same]].
        apply String.eqb_eq in Same. subst f.
        destruct Names as [E|[E|[E|[E|[E|[]]]]]];subst g;reflexivity. }
      exact (M.steps _ _ _ _ _ _ Limb Arity Call Small Hot).
    - apply existsb_exists in Remaining as [g [Names Same]].
      apply String.eqb_eq in Same. subst f. destruct Names as [E|[E|[E|[]]]];subst g.
      + exact (A.mul _ _ _ _ _ _ _ _ Call Small Hot).
      + exact (S.shl _ _ _ _ _ _ _ _ Call Small Hot).
      + exact (S.shr _ _ _ _ _ _ _ _ Call Small Hot). }
  intro Positive. unfold A.Exact in End. rewrite End. apply Z.le_refl.
Qed.

Definition four := [Var 0;Var 1;Var 2;Var 3].
Definition finish i j y :=
  Seq (Call [y] "intern_lit" [Var i;Var j]) (Return [Var y]).
Definition saved f :=
  Seq (Assign 4 (Ld64 1 (Const (W 0)))) (Seq (Call [5%nat] f four) (finish 4 5 6)).
Definition first f := Seq (Call [4%nat;5%nat] f four) (finish 4 5 6).
Definition second := Seq (Call [4%nat;5%nat;6%nat;7%nat] "nat_divmod" four) (finish 6 7 8).
Definition power :=
  Seq (Call [5%nat;6%nat] "nat_pow" [Var 0;Var 1;Var 4])
    (Seq (Call [7%nat] "intern_lit" [Var 5;Var 6]) (Return [Const (W 1);Var 7])).

Local Ltac reduce H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
    setHeap setLocs setLoc Nat.eqb hd tl negb four] in H.
Lemma ready k i j y s :
  Inside (heap s) (locals s i) (locals s j) -> Scoped k (finish i j y) s.
Proof.
  intro Fit. split;[|intros;exact I].
  apply literal. intros vs Values. reduce Values. injection Values as Same. subst vs. exact Fit.
Qed.

Lemma simple k f s : binary f = true -> C.Hot (heap s) -> Scoped k (saved f) s.
Proof.
  intros Allowed [Small Hot]. split;[exact I|]. intros mid Fetch. reduce Fetch.
  destruct (ld64 (heap s) (tier0 1) (W 0)) as [ptr|err] eqn:Read; reduce Fetch;[|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Read) as Base. change (poolTop (heap s) = ptr) in Base.
  subst ptr. injection Fetch as Same. subst mid.
  split.
  - apply usual. unfold binary,M.limb in Allowed. apply orb_true_iff in Allowed as [Limb|Rest].
    + apply existsb_exists in Limb as [g [Names Same]]. apply String.eqb_eq in Same. subst f.
      destruct Names as [E|[E|[E|[E|[E|[]]]]]];subst g;reflexivity.
    + apply existsb_exists in Rest as [g [Names Same]]. apply String.eqb_eq in Same. subst f.
      destruct Names as [E|[E|[E|[]]]];subst g;reflexivity.
  - intros t Body. reduce Body. rewrite invoke_from_run in Body. reduce Body.
    destruct (run P k f [locals s 0;locals s 1;locals s 2;locals s 3] (heap s))
      as [[vs out]|err] eqn:Call;reduce Body;[|discriminate].
    injection Body as Done. subst t. apply ready.
    exact (result _ _ _ _ _ _ _ _ _ Allowed Call Small Hot).
Qed.

Lemma quotient k s : C.Hot (heap s) -> Scoped k (first "nat_divmod") s.
Proof.
  intros [Small Hot]. split;[apply usual;reflexivity|].
  intros t Body. reduce Body. rewrite invoke_from_run in Body. reduce Body.
  destruct (run P k "nat_divmod" [locals s 0;locals s 1;locals s 2;locals s 3] (heap s))
    as [[vs out]|err] eqn:Call;reduce Body;[|discriminate].
  injection Body as Done. subst t. apply ready.
  exact (proj1 (D.divmod _ _ _ _ _ _ _ _ Call Small Hot)).
Qed.
Lemma remainder k s :
  C.Hot (heap s) -> (locals s 3 = W 0 -> Inside (heap s) (locals s 0) (locals s 1)) ->
  Scoped k second s.
Proof.
  intros [Small Hot] Fit. split;[apply usual;reflexivity|].
  intros t Body. reduce Body. rewrite invoke_from_run in Body. reduce Body.
  destruct (run P k "nat_divmod" [locals s 0;locals s 1;locals s 2;locals s 3] (heap s))
    as [[vs out]|err] eqn:Call;reduce Body;[|discriminate].
  injection Body as Done. subst t. apply ready.
  exact (proj2 (D.divmod _ _ _ _ _ _ _ _ Call Small Hot) Fit).
Qed.
Lemma gcd k s :
  C.Hot (heap s) -> G.Pick (heap s) (locals s 0) (locals s 1) (locals s 2) (locals s 3) ->
  Scoped k (first "nat_gcd") s.
Proof.
  intros [Small Hot] Fit. split;[apply usual;reflexivity|].
  intros t Body. reduce Body. rewrite invoke_from_run in Body. reduce Body.
  destruct (run P k "nat_gcd" [locals s 0;locals s 1;locals s 2;locals s 3] (heap s))
    as [[vs out]|err] eqn:Call;reduce Body;[|discriminate].
  injection Body as Done. subst t. apply ready.
  exact (G.gcd _ _ _ _ _ _ _ _ Call Small Hot Fit).
Qed.

Lemma powered k s : C.Hot (heap s) -> Scoped k power s.
Proof.
  intros [Small Hot]. split;[apply usual;reflexivity|].
  intros t Body. reduce Body. rewrite invoke_from_run in Body. reduce Body.
  destruct (run P k "nat_pow" [locals s 0;locals s 1;locals s 4] (heap s))
    as [[vs out]|err] eqn:Call;reduce Body;[|discriminate].
  injection Body as Done. subst t. split;[|intros;exact I].
  apply literal. intros values Args. reduce Args. injection Args as Eq. subst values.
  change (Inside out (hd (W 0) vs) (hd (W 0) (tl vs))).
  intro Positive. pose proof (proj2 (AguaLPendingTailPow.pow _ _ _ _ _ _ _ Call Small Hot)) as End.
  unfold AguaLPendingTailPow.Slice in End. rewrite End. apply Z.le_refl.
Qed.
End AguaLPendingLiteralWrappers.
