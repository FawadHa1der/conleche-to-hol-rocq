(** An indexed history for the real, inlined rom_names_to traversal.
    Each item records one completed checked store, including the reader
    depth and its incoming and outgoing heaps. No history is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLCheckLoadedNames AguaLPhysicalLayout.
Import ListNotations X64Words AguaLCheckLoadedNames AguaLPhysicalLayout.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLRomNameHistory.

Record NameEvent := Event {
  depth : nat;
  position : nat;
  cursor : word;
  before : AguaL.mem;
  values : list word;
  readHeap : AguaL.mem
}.

Definition ValidEvent e :=
  oneName (depth e) (cursor e) (before e) = AguaL.Ok (values e,readHeap e) /\
  AguaL.bound (address (position e)) (AguaL.words (readHeap e) (AguaL.tier0 128)) = true.

Inductive History : nat -> nat -> nat -> word -> AguaL.mem -> list NameEvent ->
    AguaL.result (word * AguaL.mem) -> Prop :=
| NoFuel n i a m : History 0 n i a m [] (AguaL.Error AguaL.OutOfFuel)
| Finished k i a m : History (Datatypes.S k) 0 i a m [] (AguaL.Ok (a,m))
| ReaderError k n i a m err :
    oneName k a m = AguaL.Error err ->
    History (Datatypes.S k) (Datatypes.S n) i a m [] (AguaL.Error err)
| IndexError k n i a m vs h :
    oneName k a m = AguaL.Ok (vs,h) ->
    AguaL.bound (address i) (AguaL.words h (AguaL.tier0 128)) = false ->
    History (Datatypes.S k) (Datatypes.S n) i a m [] (AguaL.Error AguaL.OutOfBounds)
| StoredName k n i a m vs h es r :
    oneName k a m = AguaL.Ok (vs,h) ->
    AguaL.bound (address i) (AguaL.words h (AguaL.tier0 128)) = true ->
    History k n (Datatypes.S i) (nameCursor vs) (vectorStore h (address i) vs) es r ->
    History (Datatypes.S k) (Datatypes.S n) i a m (Event k i a m vs h :: es) r.

Lemma next_address i : add (address i) (W 1) = address (Datatypes.S i).
Proof.
  unfold add, address. rewrite U_W, W_add_mod. change (U (W 1)) with 1.
  rewrite Nat2Z.inj_succ. f_equal. lia.
Qed.

Lemma positive_count n :
  Z.of_nat (Datatypes.S n) < wordModulus ->
  eqb (address (Datatypes.S n)) (W 0) = false /\
  sub (address (Datatypes.S n)) (W 1) = address n.
Proof.
  intro Fit. split.
  - unfold eqb. rewrite address_value by exact Fit. change (U (W 0)) with 0.
    apply Z.eqb_neq. lia.
  - unfold sub. rewrite address_value by exact Fit. change (U (W 1)) with 1.
    unfold address. f_equal. lia.
Qed.

Local Opaque oneName nameCursor vectorStore AguaL.bound.
Lemma walk_positive k n i a m : Z.of_nat (Datatypes.S n) < wordModulus ->
  walkNames (Datatypes.S k) a (address (Datatypes.S n)) (address i) m =
  match oneName k a m with
  | AguaL.Error err => AguaL.Error err
  | AguaL.Ok (vs,h) =>
    if AguaL.bound (address i) (AguaL.words h (AguaL.tier0 128))
    then walkNames k (nameCursor vs) (address n) (address (Datatypes.S i))
      (vectorStore h (address i) vs)
    else AguaL.Error AguaL.OutOfBounds
  end.
Proof.
  intros Fit. destruct (positive_count n Fit) as [Nonzero Pred].
  cbn [walkNames]. rewrite Nonzero, Pred, next_address. reflexivity.
Qed.

Theorem history_exists k n i a m : Z.of_nat n < wordModulus ->
  exists es, History k n i a m es (walkNames k a (address n) (address i) m).
Proof.
  revert n i a m. induction k as [|k IH]; intros n i a m Fit.
  - exists []. exact (NoFuel n i a m).
  - destruct n as [|n].
    + exists []. exact (Finished k i a m).
    + rewrite (walk_positive k n i a m Fit).
      destruct (oneName k a m) as [[vs h]|err] eqn:Read.
      * destruct (AguaL.bound (address i) (AguaL.words h (AguaL.tier0 128))) eqn:Check.
        -- destruct (IH n (Datatypes.S i) (nameCursor vs) (vectorStore h (address i) vs)
             ltac:(lia)) as [es Steps].
           exists (Event k i a m vs h :: es). exact (StoredName k n i a m vs h es _ Read Check Steps).
        -- exists []. exact (IndexError k n i a m vs h Read Check).
      * exists []. exact (ReaderError k n i a m err Read).
Qed.

Theorem history_sound k n i a m es r :
  History k n i a m es r -> Z.of_nat n < wordModulus ->
  walkNames k a (address n) (address i) m = r.
Proof.
  intro H. induction H as [n i a m|k i a m|k n i a m err Read|
    k n i a m vs h Read Check|k n i a m vs h es r Read Check Rest IH]; intro Fit.
  - reflexivity.
  - reflexivity.
  - rewrite (walk_positive k n i a m Fit), Read. reflexivity.
  - rewrite (walk_positive k n i a m Fit), Read, Check. reflexivity.
  - rewrite (walk_positive k n i a m Fit), Read, Check. apply IH. lia.
Qed.

Theorem history_length k n i a m es r :
  History k n i a m es r ->
  (List.length es <= n)%nat /\
  (forall c t, r = AguaL.Ok (c,t) -> List.length es = n /\ (n < k)%nat).
Proof.
  intro H. induction H as [n i a m|k i a m|k n i a m err Read|
    k n i a m vs h Read Check|k n i a m vs h es r Read Check Rest IH].
  - split; [cbn; lia|intros c t E; discriminate].
  - split; [reflexivity|intros c t E; split; [reflexivity|lia]].
  - split; [cbn; lia|intros c t E; discriminate].
  - split; [cbn; lia|intros c t E; discriminate].
  - destruct IH as [Bound Success]. cbn [List.length]. split; [lia|].
    intros c t Eq. destruct (Success c t Eq). split; lia.
Qed.

Theorem history_at k n i a m es r :
  History k n i a m es r ->
  forall j e, nth_error es j = Some e ->
    position e = (i+j)%nat /\ k = (depth e + Datatypes.S j)%nat /\ ValidEvent e.
Proof.
  intro H. induction H as [n i a m|k i a m|k n i a m err Read|
    k n i a m vs h Read Check|k n i a m vs h es r Read Check Rest IH].
  - intros [|j] e At. all: discriminate.
  - intros [|j] e At. all: discriminate.
  - intros [|j] e At. all: discriminate.
  - intros [|j] e At. all: discriminate.
  - intros [|j] e At.
    + cbn [nth_error] in At. injection At as Same. subst e.
      cbn [position depth]. split; [lia|]. split; [lia|]. exact (conj Read Check).
    + destruct (IH j e At) as [Pos [Fuel Valid]]. split; [lia|]. split; [lia|exact Valid].
Qed.

Definition Accounted k n i a m r :=
  exists es, History k n i a m es r /\
    (List.length es <= n)%nat /\
    (forall c t, r = AguaL.Ok (c,t) -> List.length es = n /\ (n < k)%nat) /\
    (forall j e, nth_error es j = Some e ->
      position e = (i+j)%nat /\ k = (depth e + Datatypes.S j)%nat /\ ValidEvent e).

Theorem account_walk k n i a m : Z.of_nat n < wordModulus ->
  Accounted k n i a m (walkNames k a (address n) (address i) m).
Proof.
  intro Fit. destruct (history_exists k n i a m Fit) as [es H].
  destruct (history_length k n i a m es _ H) as [Bound Full].
  exists es. exact (conj H (conj Bound (conj Full (history_at k n i a m es _ H)))).
Qed.

End AguaLRomNameHistory.
Print Assumptions AguaLRomNameHistory.history_sound AguaLRomNameHistory.account_walk.
