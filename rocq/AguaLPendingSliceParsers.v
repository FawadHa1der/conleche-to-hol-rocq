(** Start the six parser proofs at the reached source calls. In each
    parser, argument-list length makes the initial count exactly zero.
    Every list publication can be reached before the loop exits. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLInlineBody
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceBinary
  AguaLPendingSliceBounds AguaLPendingSliceCount AguaLPendingSliceNumbers
  AguaLPendingSliceStrings AguaCheckerSourceData AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLPendingLqPath
  AguaLPendingSliceTrace AguaLPendingSliceBounds AguaLPendingSliceCount.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSliceParsers.
Local Notation P := AguaCheckerSourceProgram.
Local Notation remaining := (AguaLPendingSliceBinary.remaining).
Definition parses name := remaining name = true /\ name <> "pls_arm".
Fixpoint few c :=
  match c with
  | Seq a b | Ite _ a b => few a && few b
  | While _ a => few a
  | Call _ name args => negb (remaining name) || Nat.leb (List.length args) 3
  | _ => true
  end.
Definition checked (p : program) := forallb (fun d => few (body (snd d))) p.
Lemma check : checked P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma found p : checked p = true -> forall name fd,
  lookup p name = Some fd -> few (body fd) = true.
Proof.
  induction p as [|[f code] rest IH];intros Check name fd Find;[discriminate|].
  cbn [checked forallb snd] in Check. apply andb_true_iff in Check as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb name f) eqn:Eqn.
  - injection Find as Eq. subst fd. exact Head.
  - exact (IH Tail _ _ Find).
Qed.

Local Opaque AguaCheckerSourceProgram AguaCheckerSourceData0010 W U exec invoke.
Lemma entry name fd k args values s :
  parses name -> few (Call [] name args) = true ->
  evalArgs args s = Ok values -> lookup P name = Some fd ->
  Track k (body fd) (State (heap s) (localsInit values)).
Proof.
  intros [Pick Avoid] Few Args Find. cbn [few] in Few. rewrite Pick in Few.
  cbn [negb orb] in Few. rewrite <- (@AguaLInlineBody.eval_args_length args s values Args) in Few.
  assert (Zero : locals (State (heap s) (localsInit values)) 3 = W 0).
  { destruct values as [|a [|b [|c [|d rest]]]]; try discriminate Few;reflexivity. }
  unfold AguaLPendingSliceBinary.remaining in Pick.
  apply existsb_exists in Pick as [f [Name Eq]]. apply String.eqb_eq in Eq. subst name.
  cbn [List.In] in Name. repeat destruct Name as [<-|Name]; try contradiction;
    try solve [exfalso;apply Avoid;reflexivity].
  - rewrite AguaLPendingSliceNumbers.live_list in Find. injection Find as Same. subst fd.
    exact (AguaLPendingSliceNumbers.listed (Len8 243) (Ld8 243 (Var 1))
      "num_end" "read_nat" k _ eq_refl eq_refl Zero).
  - rewrite AguaLPendingSliceNumbers.live_decimal in Find. injection Find as Same. subst fd.
    exact (AguaLPendingSliceNumbers.counted "dec_chunk" k _ eq_refl Zero).
  - rewrite AguaLPendingSliceNumbers.rom_list in Find. injection Find as Same. subst fd.
    exact (AguaLPendingSliceNumbers.listed (Const (W 15700)) (Ldc AguaCheckerSourceData0010 (Var 1))
      "pre_num_end" "pre_read_nat" k _ eq_refl eq_refl Zero).
  - rewrite AguaLPendingSliceNumbers.rom_decimal in Find. injection Find as Same. subst fd.
    exact (AguaLPendingSliceNumbers.counted "pre_dec_chunk" k _ eq_refl Zero).
  - rewrite AguaLPendingSliceStrings.rom in Find. injection Find as Same. subst fd.
    exact (AguaLPendingSliceStrings.strings (Const (W 15700)) (RomBytes AguaCheckerSourceData0010)
      AguaCheckerSourceData0001 "pre_esc_one" k _ eq_refl Zero).
  - rewrite AguaLPendingSliceStrings.live in Find. injection Find as Same. subst fd.
    exact (AguaLPendingSliceStrings.strings (Len8 243) (ArrBytes 243)
      AguaCheckerSourceData0001 "esc_one" k _ eq_refl Zero).
Qed.

Theorem reached fuel initial owner k c s :
  site fuel initial owner k c s -> few c = true /\ (parses owner -> Track k c s).
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH Prefix
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test Prefix
    |owner k outputs name args s values fd Parent IH Args Lookup].
  - split; [exact (found _ check _ _ Lookup)|intros [Bad _];discriminate Bad].
  - destruct IH as [Both Good]. cbn [few] in Both. apply andb_true_iff in Both as [A B].
    split; [exact A|intro Pick;exact (proj1 (Good Pick))].
  - destruct IH as [Both Good]. cbn [few] in Both. apply andb_true_iff in Both as [A B].
    split; [exact B|intro Pick;exact (proj2 (Good Pick) mid Prefix)].
  - destruct IH as [Both Good]. cbn [few] in Both. apply andb_true_iff in Both as [A B].
    destruct b.
    + split; [exact A|intro Pick;exact (proj1 (Good Pick))].
    + split; [exact B|intro Pick;exact (proj2 (Good Pick))].
  - split; [exact (proj1 IH)|]. intro Pick.
    destruct (proj2 IH Pick) as (Q & Start & Keep & Body).
    exact (Body (Datatypes.S k) s Start).
  - split; [exact (proj1 IH)|]. intro Pick.
    destruct (proj2 IH Pick) as (Q & Start & Keep & Body).
    exists Q. exact (conj (Keep k s mid Start Prefix) (conj Keep Body)).
  - split; [exact (found _ check _ _ Lookup)|].
    intro Pick. exact (entry _ _ k args values s Pick (proj1 IH) Args Lookup).
Qed.

Theorem parsed fuel initial owner k b d s x y :
  AguaLPendingSliceBinary.remaining owner = true -> owner <> "pls_arm" ->
  site fuel initial owner (Datatypes.S k) (St64 1 (Const (W 0)) (Binary BAdd b d)) s ->
  evalE b s = Ok x -> evalE d s = Ok y -> Capacity (heap s) -> Reserved (heap s) x y.
Proof.
  intros Pick Other Path Base Count.
  exact (proj2 (reached _ _ _ _ _ _ Path) (conj Pick Other) b d x y eq_refl Base Count).
Qed.
End AguaLPendingSliceParsers.
Print Assumptions AguaLPendingSliceParsers.check AguaLPendingSliceParsers.entry
  AguaLPendingSliceParsers.reached AguaLPendingSliceParsers.parsed.
