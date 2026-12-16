(** Equality at a bounded C string comparison, including the NUL rule.
    Read only the two current bytes. On a mismatch or either equal NUL
    the result does not depend on any subsequent byte. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes
  X64MainArgv X64MainTest32 X64OutputSteps.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes
  X64MainArgv X64MainTest32 X64OutputSteps.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MainCompareBytes.

Fixpoint compareN n (m : memory) p q : option comparison :=
  match n with
  | O => Some Eq
  | Datatypes.S k =>
    match m p, m q with
    | Some x, Some y =>
      if UB x =? UB y then
        if UB y =? 0 then Some Eq
        else compareN k m (add p (W 1)) (add q (W 1))
      else Some (Z.compare (UB x) (UB y))
    | _,_ => None
    end
  end.

Local Opaque UB W add.

Lemma head_tail m p b bs :
  BytesAt m p (b :: bs) <->
  m p = Some b /\ BytesAt m (add p (W 1)) bs.
Proof.
  split.
  - intro Read. split.
    + pose proof (Read O b eq_refl) as H. now rewrite offset_zero in H.
    + intros i x At. rewrite offset_next. exact (Read (Datatypes.S i) x At).
  - intros [H K] [|i] x At.
    + cbn [nth_error] in At. injection At as E. now rewrite offset_zero, <- E.
    + rewrite <- offset_next. exact (K i x At).
Qed.

Lemma equal_nonzero m xs : forall p q,
  Forall (fun b => UB b <> 0) xs -> BytesAt m q xs ->
  (compareN (List.length xs) m p q = Some Eq <-> BytesAt m p xs).
Proof.
  induction xs as [|y ys IH]; intros p q Clear Right.
  - split; [intros _ [|i] x At; discriminate|intros; reflexivity].
  - apply head_tail in Right as [Y Read].
    inversion Clear as [|z zs NZ Rest]; subst.
    rewrite head_tail. cbn [List.length compareN]. rewrite Y.
    destruct (m p) as [x|] eqn:X; [|split; [discriminate|intros [E _]; discriminate]].
    destruct (UB x =? UB y) eqn:Test.
    + apply Z.eqb_eq in Test.
      assert (Same : x = y) by exact (@unsigned_injective 8 x y Test).
      rewrite (proj2 (Z.eqb_neq (UB y) 0) NZ), (IH _ _ Rest Read).
      subst x. split; [intro H; exact (conj eq_refl H)|intros [_ H]; exact H].
    + apply Z.eqb_neq in Test. split.
      * intro H. injection H as E. apply Z.compare_eq_iff in E. contradiction.
      * intros [E _]. injection E as Same. subst x. contradiction.
Qed.

Definition prefix := [B 45; B 45; B 106; B 111; B 98; B 115; B 61].

Lemma prefix_nonzero : Forall (fun b => UB b <> 0) prefix.
Proof.
  unfold prefix. repeat constructor; rewrite UB_B; discriminate.
Qed.

Theorem jobs_bytes m bias arg :
  JobsAt m bias ->
  (compareN 7 m arg (site bias 3764) = Some Eq <-> BytesAt m arg prefix).
Proof.
  intro Jobs.
  change (BytesAt m (site bias 3764) (prefix ++ [B 0])) in Jobs.
  exact (equal_nonzero m prefix arg _ prefix_nonzero (proj1 (bytes_split _ _ _ _ Jobs))).
Qed.

(** The external service has defined reads and returns a C int with
    the zero/nonzero convention. The other bits are unconstrained. *)
Definition ComparisonResult sent stop :=
  exists cmp,
    compareN 7 (dmem sent) (regs sent RDI) (regs sent RSI) = Some cmp /\
    (low stop RAX = 0 <-> cmp = Eq).

Theorem result_iff sent stop arg bias :
  regs sent RDI = arg -> regs sent RSI = site bias 3764 ->
  JobsAt (dmem sent) bias -> ComparisonResult sent stop ->
  (low stop RAX = 0 <-> BytesAt (dmem sent) arg prefix).
Proof.
  intros Ptr Pattern Jobs (cmp & Read & Zero).
  rewrite Ptr, Pattern in Read.
  rewrite <- (jobs_bytes _ _ _ Jobs), Read, Zero.
  split; [now intros ->|intro H; now injection H].
Qed.

End X64MainCompareBytes.
