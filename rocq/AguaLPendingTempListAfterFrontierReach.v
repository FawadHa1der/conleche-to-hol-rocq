(** Check both incoming edges of nat_mad and both incoming edges of
    utf8_put. Only these four parsers need argument-count and helper
    position invariants. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLAbiLayout AguaLInlineBody
  AguaLArenaPool AguaLFrontNatLiteralArithmeticCode AguaLFrontUtf8Code
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff AguaLPendingSliceWrites
  AguaLPendingSliceCount AguaLPendingSliceNumbers AguaLPendingSliceStrings
  AguaLPendingSliceBinary AguaLPendingSliceParsers
  AguaLPendingTempListAfterFrontierOffsets AguaLPendingTempListAfterFrontierParsers
  AguaLPendingTempListAfterFrontierMad AguaLPendingTempListAfterFrontierUtf8
  AguaCheckerSourceProgram AguaCheckerSourceData.
Import ListNotations X64Words X64CompilerBin AguaL AguaLAbiLayout AguaLArenaPool
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingSliceCount AguaLPendingTempListAfterFrontierOffsets
  AguaLPendingTempListAfterFrontierParsers.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterFrontierReach.
Local Notation P := AguaCheckerSourceProgram.
Definition parser f := existsb (String.eqb f)
  ["nat_dec";"pre_nat_dec";"str_put_esc";"pre_str_put_esc"].
Definition covered f := parser f || helper f || String.eqb f "rom_lit".
Fixpoint locked c := match c with
  | Seq a b | Ite _ a b => locked a && locked b
  | While _ a => locked a
  | Call _ f _ => negb (helper f)
  | _ => true
  end.
Definition checked (p : program) :=
  forallb (fun d => parser (fst d) || locked (body (snd d))) p.
Lemma check : checked P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma found p : checked p = true -> forall name fd,
  lookup p name = Some fd -> parser name = true \/ locked (body fd) = true.
Proof.
  induction p as [|[f code] rest IH];intros Check name fd Find;[discriminate|].
  cbn [checked forallb fst snd] in Check. apply andb_true_iff in Check as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb name f) eqn:Eqn.
  - injection Find as Eq. subst fd. apply String.eqb_eq in Eqn. subst name.
    apply orb_true_iff in Head. exact Head.
  - exact (IH Tail _ _ Find).
Qed.
Local Opaque AguaCheckerSourceProgram AguaCheckerSourceData0010 abiFuelM W U exec invoke.
Lemma caller fuel initial owner k c s : site fuel initial owner k c s ->
  parser owner = true \/ locked c = true.
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH Prefix
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test Prefix
    |owner k outputs name args s values fd Parent IH Args Lookup].
  - exact (found _ check _ _ Lookup).
  - destruct IH as [Yes|Both];[left;exact Yes|right]. cbn [locked] in Both.
    exact (proj1 (proj1 (andb_true_iff _ _) Both)).
  - destruct IH as [Yes|Both];[left;exact Yes|right]. cbn [locked] in Both.
    exact (proj2 (proj1 (andb_true_iff _ _) Both)).
  - destruct IH as [Yes|Both];[left;exact Yes|right]. cbn [locked] in Both.
    apply andb_true_iff in Both as [A B]. destruct b;assumption.
  - exact IH.
  - exact IH.
  - exact (found _ check _ _ Lookup).
Qed.
Lemma arity name : parser name = true -> AguaLPendingSliceBinary.remaining name = true.
Proof.
  unfold parser. intro Pick. apply existsb_exists in Pick as [f [Names Eq]].
  apply String.eqb_eq in Eq. subst name.
  cbn [List.In] in Names. repeat destruct Names as [<-|Names];try contradiction;reflexivity.
Qed.
Lemma entry name fd k args values s :
  parser name = true -> AguaLPendingSliceParsers.few (Call [] name args) = true ->
  evalArgs args s = Ok values -> lookup P name = Some fd ->
  Scope k (body fd) (State (heap s) (localsInit values)).
Proof.
  intros Pick Few Args Find. cbn [AguaLPendingSliceParsers.few] in Few.
  rewrite (arity _ Pick) in Few. cbn [negb orb] in Few.
  rewrite <- (@AguaLInlineBody.eval_args_length args s values Args) in Few.
  assert (Zero : locals (State (heap s) (localsInit values)) 3 = W 0).
  { destruct values as [|a [|b [|c [|d rest]]]]; try discriminate Few;reflexivity. }
  unfold parser in Pick. apply existsb_exists in Pick as [f [Names Eq]].
  apply String.eqb_eq in Eq. subst name.
  cbn [List.In] in Names. repeat destruct Names as [<-|Names];try contradiction.
  - rewrite AguaLPendingSliceNumbers.live_decimal in Find. injection Find as Same. subst fd.
    exact (decimal "dec_chunk" k _ eq_refl eq_refl Zero).
  - rewrite AguaLPendingSliceNumbers.rom_decimal in Find. injection Find as Same. subst fd.
    exact (decimal "pre_dec_chunk" k _ eq_refl eq_refl Zero).
  - rewrite AguaLPendingSliceStrings.live in Find. injection Find as Same. subst fd.
    exact (escaped (Len8 243) (ArrBytes 243) AguaCheckerSourceData0001
      "esc_one" k _ eq_refl eq_refl Zero).
  - rewrite AguaLPendingSliceStrings.rom in Find. injection Find as Same. subst fd.
    exact (escaped (Const (W 15700)) (RomBytes AguaCheckerSourceData0010)
      AguaCheckerSourceData0001 "pre_esc_one" k _ eq_refl eq_refl Zero).
Qed.
Section Actual.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Theorem reached owner k c s :
  At owner k c s -> covered owner = true -> Scope k c s.
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH Prefix
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test Prefix
    |owner k outputs name args s values fd Parent IH Args Lookup];intro Pick.
  - discriminate Pick.
  - exact (proj1 (IH Pick)).
  - exact (proj2 (IH Pick) mid Prefix).
  - destruct b;[exact (proj1 (IH Pick))|exact (proj2 (IH Pick))].
  - destruct (IH Pick) as (Q & Start & Keep & Body).
    exact (Body (Datatypes.S k) s Start Test).
  - destruct (IH Pick) as (Q & Start & Keep & Body).
    exists Q. exact (conj (Keep k s mid Start Prefix) (conj Keep Body)).
  - unfold covered in Pick. apply orb_true_iff in Pick as [Main|Rom].
    + apply orb_true_iff in Main as [Parse|Child].
      * exact (entry _ _ k args values s Parse
          (proj1 (AguaLPendingSliceParsers.reached _ _ _ _ _ _ Parent)) Args Lookup).
      * assert (Yes : covered owner = true).
        { destruct (caller _ _ _ _ _ _ Parent) as [Parse|No].
          - unfold covered. rewrite Parse. reflexivity.
          - cbn [locked] in No. rewrite Child in No. discriminate. }
        pose proof (IH Yes Child _ Args
          (AguaLPendingSliceWrites.small input pins _ _ _ _ Parent)) as Start.
        unfold helper in Child. apply orb_true_iff in Child as [Mad|Utf8].
        -- apply String.eqb_eq in Mad. subst name.
           rewrite AguaLPendingTempListAfterFrontierMad.mad_code in Lookup.
           injection Lookup as Same. subst fd.
           exact (AguaLPendingTempListAfterFrontierMad.mad k _ Start).
        -- apply String.eqb_eq in Utf8. subst name.
           rewrite AguaLPendingSliceStrings.utf8 in Lookup. injection Lookup as Same. subst fd.
           exact (AguaLPendingTempListAfterFrontierUtf8.emitter k _ Start).
    + apply String.eqb_eq in Rom. subst name.
      rewrite AguaLPendingTempListAfterFrontierMad.rom_code in Lookup.
      injection Lookup as Same. subst fd. exact (AguaLPendingTempListAfterFrontierMad.rom k _).
Qed.
Theorem position owner k tier j e s u x :
  At owner (Datatypes.S k) (St64T 0 tier j e) s ->
  covered owner = true -> evalE tier s = Ok u -> evalE j s = Ok x ->
  u = poolTier (poolTop (heap s)) /\ U (poolIndex (poolTop (heap s))) <= U x.
Proof.
  intros Path Pick Tag Index.
  exact (reached _ _ _ _ Path Pick u x Tag Index
    (AguaLPendingSliceWrites.small input pins _ _ _ _ Path)).
Qed.
End Actual.
End AguaLPendingTempListAfterFrontierReach.
Print Assumptions AguaLPendingTempListAfterFrontierReach.reached
  AguaLPendingTempListAfterFrontierReach.position.
