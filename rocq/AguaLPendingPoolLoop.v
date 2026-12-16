(** The arithmetic loops may write arbitrary words through their
    saved high tier. The cursor, capacity and low tier are unchanged. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLReadOnlyCalls
  AguaLArenaPool AguaLArenaMemory AguaLArenaWriteRecord AguaLPendingBlockPrepare
  AguaLPendingScratchPool AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLBceState AguaLReadOnlyCalls
  AguaLArenaPool AguaLArenaMemory AguaLArenaWriteRecord AguaLPendingScratchPool.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingPoolLoop.
Local Notation P := AguaCheckerSourceProgram.

Definition reader name := existsb (String.eqb name)
  ["nat_limb";"mac_hi";"add_carry";"sub_borrow"].
Lemma closed : readOnlyProgramb reader P = true.
Proof. vm_compute. reflexivity. Qed.

Definition avoids (ls ys : list nat) :=
  forallb (fun x => negb (existsb (Nat.eqb x) ys)) ls.
Fixpoint compatible r xs c :=
  match c with
  | Skip | Stop _ => true
  | Assign y _ => avoids (r :: xs) [y]
  | St64T 0 (Var v) _ _ => Nat.eqb v r
  | Call ys name _ => reader name && avoids (r :: xs) ys
  | Seq a b | Ite _ a b => compatible r xs a && compatible r xs b
  | While _ a => compatible r xs a
  | _ => false
  end.

Local Opaque AguaCheckerSourceProgram exec invoke set64 bound.

Definition Saved r xs s t :=
  (forall l, In l (r::xs) -> locals t l = locals s l) /\
  poolTop (heap t) = poolTop (heap s) /\
  capacity (heap t) = capacity (heap s) /\
  words (heap t) (tier0 0) = words (heap s) (tier0 0).

Lemma same r xs s : Saved r xs s s.
Proof. split; [intros; reflexivity|repeat split]. Qed.

Lemma high r xs s t : Saved r xs s t -> locals s r = W 1 -> locals t r = W 1.
Proof. intros [Equal _] Tier. rewrite (Equal r (or_introl eq_refl)). exact Tier. Qed.

Lemma join r xs s t u : Saved r xs s t -> Saved r xs t u -> Saved r xs s u.
Proof.
  intros (L & A & B & C) (M & D & E & F).
  split; [intros l InL; exact (eq_trans (M _ InL) (L _ InL))|].
  exact (conj (eq_trans D A) (conj (eq_trans E B) (eq_trans F C))).
Qed.

Lemma slots r xs s ys vs :
  avoids (r :: xs) ys = true -> Saved r xs s (setLocs s ys vs).
Proof.
  unfold avoids. rewrite forallb_forall. intro OK. split.
  - intros l InL. apply AguaLPendingBlockPrepare.slots.
    exact (proj1 (negb_true_iff _) (OK l InL)).
  - assert (Heap : heap (setLocs s ys vs) = heap s).
    { revert s vs. clear OK. induction ys as [|y ys IH]; intros s vs; [reflexivity|].
      cbn [setLocs]. rewrite IH. reflexivity. }
    rewrite Heap. repeat split.
Qed.

Lemma store r xs s i v : Saved r xs s
    (setHeap s (set64 (heap s) (tierA 0 (W 1)) i v)).
Proof.
  split; [intros; reflexivity|]. cbn [heap setHeap].
  split.
  - unfold poolTop. apply read_word_set64_other. discriminate.
  - split.
    + unfold capacity. rewrite size_set64. reflexivity.
    + apply words_set64_other. change (tier0 0 <> Tiered 0 true). discriminate.
Qed.

Definition Good k r xs c :=
  forall s sig t, step P (exec P k) c s = Ok (sig,t) ->
    compatible r xs c = true -> locals s r = W 1 -> sig = Normal /\ Saved r xs s t.

Lemma body_sound k r xs :
  (forall c s sig t, exec P k c s = Ok (sig,t) ->
    compatible r xs c = true -> locals s r = W 1 -> sig = Normal /\ Saved r xs s t) ->
  forall c, Good k r xs c.
Proof.
  intro Rec.
  induction c as [|y e|a i e|a i e|a IHa b IHb|test a IHa b IHb|test a IH| |es|ys name args|e
    |g e|a tier i e|d di src si n|d di src si n|y src i e classes|a tier i e];
    intros s sig t Run Clean Tier; cbn [compatible] in Clean; try discriminate Clean;
    cbn [step] in Run.
  - injection Run as Signal Final. subst sig t. exact (conj eq_refl (same _ _ _)).
  - destruct (evalE e s) as [v|err]; cbn [bind] in Run; [|discriminate].
    injection Run as Signal Final. subst sig t.
    exact (conj eq_refl (slots r xs s [y] [v] Clean)).
  - apply andb_true_iff in Clean as [A B].
    destruct (step P (exec P k) a s) as [[st mid]|err] eqn:First;
      cbn [bind] in Run; [|discriminate].
    destruct (IHa _ _ _ First A Tier) as [N Before]. subst st.
    destruct (IHb _ _ _ Run B (high _ _ _ _ Before Tier)) as [N Later].
    exact (conj N (join _ _ _ _ _ Before Later)).
  - apply andb_true_iff in Clean as [A B].
    destruct (evalC test s) as [[|]|err]; cbn [bind] in Run;
      [exact (IHa _ _ _ Run A Tier)|exact (IHb _ _ _ Run B Tier)|discriminate].
  - destruct (evalC test s) as [[|]|err]; cbn [bind] in Run; [| |discriminate].
    + destruct (step P (exec P k) a s) as [[st mid]|err] eqn:First;
        cbn [bind] in Run; [|discriminate].
      destruct (IH _ _ _ First Clean Tier) as [N Before]. subst st.
      destruct (Rec _ _ _ _ Run Clean (high _ _ _ _ Before Tier)) as [N Later].
      exact (conj N (join _ _ _ _ _ Before Later)).
    + injection Run as Signal Final. subst sig t. exact (conj eq_refl (same _ _ _)).
  - apply andb_true_iff in Clean as [Allowed Frame].
    destruct (evalArgs args s) as [ws|err]; cbn [bind] in Run; [|discriminate].
    destruct (invoke P (exec P k) name ws s) as [[vs after]|err] eqn:Call;
      cbn [bind] in Run; [|discriminate].
    pose proof (read_only_call reader P k name ws s vs after
      (read_only_program_closed _ _ closed) Allowed Call) as Unchanged.
    subst after. injection Run as Signal Final. subst sig t.
    exact (conj eq_refl (slots r xs s ys vs Frame)).
  - destruct (evalE e s); cbn [bind] in Run; discriminate.
  - destruct a as [|a]; [|discriminate Clean].
    destruct tier; cbn [compatible] in Clean; try discriminate Clean.
    match type of Clean with
    | Nat.eqb ?v r = true => apply Nat.eqb_eq in Clean; subst v
    end.
    cbn [evalE bind] in Run. rewrite Tier in Run.
    destruct (evalE i s) as [j|err]; cbn [bind] in Run; [|discriminate].
    destruct (evalE e s) as [v|err]; cbn [bind] in Run; [|discriminate].
    destruct (bound j (words (heap s) (tierA 0 (W 1)))); [|discriminate].
    injection Run as Signal Final. subst sig t. exact (conj eq_refl (store r xs s j v)).
Qed.

Theorem loop k r xs c s sig t :
  step P (exec P k) c s = Ok (sig,t) -> compatible r xs c = true ->
  locals s r = W 1 ->
  sig = Normal /\ (forall l, In l (r::xs) -> locals t l = locals s l) /\
  poolTop (heap t) = poolTop (heap s) /\ capacity (heap t) = capacity (heap s) /\
  words (heap t) (tier0 0) = words (heap s) (tier0 0).
Proof.
  revert c s sig t. induction k as [|k IH]; intros c s sig t Run Clean Tier.
  - refine (body_sound 0 r xs _ c s sig t Run Clean Tier).
    intros cmd a result b R. rewrite exec_zero in R. discriminate.
  - refine (body_sound (Datatypes.S k) r xs _ c s sig t Run Clean Tier).
    intros cmd a result b R. rewrite exec_unroll in R. exact (IH _ _ _ _ R).
Qed.

End AguaLPendingPoolLoop.
Print Assumptions AguaLPendingPoolLoop.loop.
