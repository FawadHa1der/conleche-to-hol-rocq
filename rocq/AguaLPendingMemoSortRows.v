(** Cache preservation under the four-word writes performed by ilpl_put.
    Slot indices need not be distinct: two addresses at different
    offsets cannot alias, even across 64-bit wraparound. The header is
    included while rehashing, since a published count is nonzero. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout
  AguaLPendingWorkerGraphEffects AguaLPendingMemoSortHits.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout
  AguaLPendingWorkerGraphEffects AguaLPendingMemoSortHits.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingMemoSortRows.
Definition start j := mul j (W 4).
Definition pos j n := add (start j) (W n).
Definition cell m j n := readWord m (tier0 53) (pos j n).
Definition Rows source epoch m := forall j,
  U (cell m j 0) <= U epoch /\
  (cell m j 0 = epoch -> cell m j 2 = W 0 -> Readable source (cell m j 3)).
Definition Table m := Rows m (memoStamp schema m) m.
Definition Grow m t := forall x, Readable m x -> Readable t x.
Lemma base j : pos j 0 = start j.
Proof. apply add_zero. Qed.
Lemma header n : 0 <= n < 4 -> pos (W 0) n = W n.
Proof.
  intros Range. assert (n=0 \/ n=1 \/ n=2 \/ n=3) by lia.
  destruct H as [->|[->|[->| ->]]];reflexivity.
Qed.
Lemma four : U (W 4) = 4. Proof. reflexivity. Qed.
Local Opaque W U add mul set64 X64Words.eqb.
Lemma cached m : Table m -> Cache m.
Proof.
  intros Rows j _. specialize (Rows j).
  unfold cell in Rows. rewrite base in Rows. exact Rows.
Qed.
Lemma fresh m :
  (forall j, U (cell m j 0) < U (memoStamp schema m)) -> Table m.
Proof.
  intros Earlier j. specialize (Earlier j). split; [lia|]. intros Eq. rewrite Eq in Earlier. lia.
Qed.
Lemma empty m : memoStamp schema m <> W 0 ->
  (forall i, readWord m (tier0 53) i = W 0) -> Table m.
Proof.
  intros Nonzero Empty. apply fresh. intros j. unfold cell. rewrite Empty,zero.
  pose proof (U_range (memoStamp schema m)).
  destruct (Z.eq_dec (U (memoStamp schema m)) 0) as [Eq|Other];[|lia].
  exfalso. apply Nonzero. apply U_injective. rewrite zero. exact Eq.
Qed.
Lemma transfer m t : Rows m (memoStamp schema t) t -> Grow m t -> Table t.
Proof.
  intros Before More j. destruct (Before j) as [Bound Read]. split;[exact Bound|].
  intros Stamp Key. exact (More _ (Read Stamp Key)).
Qed.
Lemma frame m t :
  Table m -> words t (tier0 53) = words m (tier0 53) ->
  U (memoStamp schema m) <= U (memoStamp schema t) -> Grow m t -> Table t.
Proof.
  intros Before Same Later More. apply (transfer m t);[|exact More]. intro j.
  unfold cell,readWord. rewrite Same. destruct (Before j) as [Bound Read].
  change (U (cell m j 0) <= U (memoStamp schema t) /\
    (cell m j 0 = memoStamp schema t -> cell m j 2 = W 0 -> Readable m (cell m j 3))).
  split;[lia|]. intro Eq. apply Read. apply U_injective. rewrite Eq in Bound |- *. lia.
Qed.

Lemma address j n : 0 <= n < 4 ->
  U (pos j n) = U (start j) + n /\ exists q, U (start j) = 4 * q.
Proof.
  intro Small. assert (Digits : U (W n) = n) by (rewrite U_W,Z.mod_small;unfold wordModulus;lia).
  assert (Aligned : exists q, U (start j) = 4 * q).
  { unfold start. rewrite mul_unsigned,four.
    exists (U j - 4611686018427387904 * (U j * 4 / wordModulus)).
    rewrite Z.mod_eq by (unfold wordModulus;lia). unfold wordModulus. ring. }
  split;[|exact Aligned]. destruct Aligned as [q Multiple].
  pose proof (U_range (start j)). unfold pos. rewrite add_unsigned,Digits.
  rewrite Z.mod_small;unfold wordModulus in *;lia.
Qed.
Lemma separated i j n p : 0 <= n < 4 -> 0 <= p < 4 ->
  pos j p = pos i n -> start j = start i /\ p = n.
Proof.
  intros N P Same. destruct (address i n N) as [A [u X]], (address j p P) as [B [v Y]].
  rewrite Same in B. split;[apply U_injective|];lia.
Qed.
Definition Put m t j p v :=
  t = set64 m (tier0 53) (pos j p) v /\ bound (pos j p) (words m (tier0 53)) = true.
Lemma write m t j p v i n :
  Put m t j p v -> 0 <= n < 4 -> 0 <= p < 4 ->
  cell t i n = if X64Words.eqb (start j) (start i) && Z.eqb p n then v else cell m i n.
Proof.
  intros [-> Inside] N P. unfold cell. rewrite read_word_set64,Inside.
  destruct (X64Words.eqb (pos j p) (pos i n)) eqn:Same.
  - apply X64Words.eqb_spec in Same. destruct (separated _ _ _ _ N P Same) as [Eq E].
    rewrite Eq,E,X64Words.eqb_refl,Z.eqb_refl. reflexivity.
  - destruct (X64Words.eqb (start j) (start i) && Z.eqb p n) eqn:Both;[|reflexivity].
    apply andb_true_iff in Both as [Eq E]. apply X64Words.eqb_spec in Eq. apply Z.eqb_eq in E.
    subst p. apply X64Words.eqb_false in Same. exfalso. apply Same. unfold pos. now rewrite Eq.
Qed.
Definition Three m t j stamp a b := exists u v,
  Put m u j 0 stamp /\ Put u v j 1 a /\ Put v t j 2 b.
Lemma three m t j stamp a b i n :
  Three m t j stamp a b -> 0 <= n < 4 ->
  cell t i n =
    if X64Words.eqb (start j) (start i) then
      if Z.eqb 2 n then b else if Z.eqb 1 n then a else if Z.eqb 0 n then stamp else cell m i n
    else cell m i n.
Proof.
  intros (u & v & A & B & D) N.
  rewrite (write _ _ _ _ _ _ _ D N ltac:(lia)),
    (write _ _ _ _ _ _ _ B N ltac:(lia)), (write _ _ _ _ _ _ _ A N ltac:(lia)).
  destruct (X64Words.eqb (start j) (start i));reflexivity.
Qed.
Lemma publish source stamp m t j a b :
  Rows source stamp m -> Three m t j stamp a b -> b <> W 0 -> Rows source stamp t.
Proof.
  intros Before Writes Positive i.
  rewrite (three _ _ _ _ _ _ i 0 Writes ltac:(lia)),
    (three _ _ _ _ _ _ i 2 Writes ltac:(lia)), (three _ _ _ _ _ _ i 3 Writes ltac:(lia)).
  destruct (X64Words.eqb (start j) (start i)); [|exact (Before i)].
  split;[apply Z.le_refl|]. intros _ Eq. contradiction (Positive Eq).
Qed.
Lemma install source stamp m t u j a b x :
  Rows source stamp m -> Three m u j stamp a b -> Put u t j 3 x ->
  (b = W 0 -> Readable source x) -> Rows source stamp t.
Proof.
  intros Before Writes Final Read i.
  rewrite (write _ _ _ _ _ i 0 Final ltac:(lia) ltac:(lia)),
    (write _ _ _ _ _ i 2 Final ltac:(lia) ltac:(lia)), (write _ _ _ _ _ i 3 Final ltac:(lia) ltac:(lia)),
    (three _ _ _ _ _ _ i 0 Writes ltac:(lia)),
    (three _ _ _ _ _ _ i 2 Writes ltac:(lia)), (three _ _ _ _ _ _ i 3 Writes ltac:(lia)).
  destruct (X64Words.eqb (start j) (start i));[|exact (Before i)].
  split;[apply Z.le_refl|]. intros _. exact Read.
Qed.
Lemma replace source stamp m t j x :
  Rows source stamp m -> Put m t j 3 x -> Readable source x -> Rows source stamp t.
Proof.
  intros Before Write Read i.
  rewrite (write _ _ _ _ _ i 0 Write ltac:(lia) ltac:(lia)),
    (write _ _ _ _ _ i 2 Write ltac:(lia) ltac:(lia)), (write _ _ _ _ _ i 3 Write ltac:(lia) ltac:(lia)).
  destruct (X64Words.eqb (start j) (start i));[|exact (Before i)].
  split;[exact (proj1 (Before i))|intros;exact Read].
Qed.
End AguaLPendingMemoSortRows.
Print Assumptions AguaLPendingMemoSortRows.install AguaLPendingMemoSortRows.frame.
