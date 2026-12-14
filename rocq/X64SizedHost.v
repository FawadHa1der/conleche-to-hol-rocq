(** Construct a static Host from the directive sizes in a linked image.
    The layout uses byte prefix sums. Adjacent labels may have the same
    address. Distinct names, positive instruction sizes and the end bound
    give the scalar, padding-free cases of Kraken.X64.WP.Host's laws.

    This file proves no encoding facts. The fetch witness below exposes
    the exact instruction whose bytes must be checked in the image. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Parse X64Layout.
Import ListNotations X64Words X64 X64Memory X64Parse X64Layout.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64SizedHost.

Definition sizedDirective := (directive * nat)%type.
Definition sizedCode (xs : list sizedDirective) := map fst xs.

Definition validWidth (x : sizedDirective) : Prop :=
  match x with
  | (Label _,n) => n = 0%nat
  | (Instruction _,n) => (1 <= n <= 15)%nat
  end.

Fixpoint labelNames (xs : list sizedDirective) : list string :=
  match xs with
  | [] => []
  | (Label name,_) :: rest => name :: labelNames rest
  | (Instruction _,_) :: rest => labelNames rest
  end.

Fixpoint totalBytes (xs : list sizedDirective) : Z :=
  match xs with
  | [] => 0
  | (_,n) :: rest => Z.of_nat n + totalBytes rest
  end.
Fixpoint sizeBefore (xs : list sizedDirective) (k : nat) {struct xs} : Z :=
  match xs,k with
  | (_,n) :: rest, Datatypes.S j => Z.of_nat n + sizeBefore rest j
  | _,_ => 0
  end.
Definition sizedPC start xs k := W (start + sizeBefore xs k).

Record SizedLayout (start : Z) (xs : list sizedDirective) : Prop := {
  sized_widths : Forall validWidth xs;
  sized_names : NoDup (labelNames xs);
  sized_lower : 0 <= start;
  sized_upper : start + totalBytes xs < wordModulus
}.

Lemma size_before_zero xs : sizeBefore xs 0 = 0.
Proof. destruct xs as [|[d n] xs]; reflexivity. Qed.

(** Compositional laws for independently checked assembly chunks. *)
Lemma sized_code_app xs ys : sizedCode (xs ++ ys) = sizedCode xs ++ sizedCode ys.
Proof. apply map_app. Qed.
Lemma sized_names_app xs ys : labelNames (xs ++ ys) = labelNames xs ++ labelNames ys.
Proof.
  induction xs as [|[d n] xs IH]; [reflexivity|].
  destruct d; cbn [app labelNames]; now rewrite IH.
Qed.
Lemma total_bytes_app xs ys : totalBytes (xs ++ ys) = totalBytes xs + totalBytes ys.
Proof.
  induction xs as [|[d n] xs IH]; [reflexivity|].
  cbn [app totalBytes]. rewrite IH. lia.
Qed.
Lemma size_before_app_left xs ys k :
  (k <= List.length xs)%nat -> sizeBefore (xs ++ ys) k = sizeBefore xs k.
Proof.
  revert k. induction xs as [|[d n] xs IH]; intros [|k] Bound.
  - now rewrite !size_before_zero.
  - cbn [List.length] in Bound. lia.
  - reflexivity.
  - cbn [app sizeBefore]. rewrite IH; [reflexivity|cbn [List.length] in Bound; lia].
Qed.
Lemma size_before_app_right xs ys k :
  sizeBefore (xs ++ ys) (List.length xs + k)%nat = totalBytes xs + sizeBefore ys k.
Proof.
  induction xs as [|[d n] xs IH]; [reflexivity|].
  cbn [app List.length Nat.add sizeBefore totalBytes]. rewrite IH. lia.
Qed.

Lemma size_before_bounds xs k : 0 <= sizeBefore xs k <= totalBytes xs.
Proof.
  revert k. induction xs as [|[d n] xs IH]; intros [|k]; cbn [sizeBefore totalBytes].
  - lia.
  - lia.
  - specialize (IH 0%nat). lia.
  - specialize (IH k). lia.
Qed.
Lemma size_before_next xs k d n :
  nth_error xs k = Some (d,n) ->
  sizeBefore xs (Datatypes.S k) = sizeBefore xs k + Z.of_nat n.
Proof.
  revert k. induction xs as [|[x w] xs IH]; intros [|k] At;
    cbn [nth_error] in At; try discriminate.
  - inversion At; subst. cbn [sizeBefore]. rewrite size_before_zero. lia.
  - cbn [sizeBefore]. rewrite (IH k At). lia.
Qed.
Lemma sized_pc_next start xs k d n :
  nth_error xs k = Some (d,n) ->
  sizedPC start xs (Datatypes.S k) = offset (sizedPC start xs k) n.
Proof.
  intro At. unfold sizedPC, offset. rewrite (size_before_next xs k d n At), U_W, W_add_mod.
  now rewrite Z.add_assoc.
Qed.
Lemma sized_unsigned start xs (H : SizedLayout start xs) k :
  U (sizedPC start xs k) = start + sizeBefore xs k.
Proof.
  destruct H as [_ _ Low High]. unfold sizedPC. rewrite U_W.
  pose proof (size_before_bounds xs k). apply Z.mod_small. lia.
Qed.
Theorem sized_addr_determines_offset start xs (H : SizedLayout start xs) j k :
  sizedPC start xs j = sizedPC start xs k -> sizeBefore xs j = sizeBefore xs k.
Proof.
  intro Same. apply (f_equal U) in Same.
  rewrite (sized_unsigned start xs H j), (sized_unsigned start xs H k) in Same. lia.
Qed.

Lemma sized_width_at start xs (H : SizedLayout start xs) k d n :
  nth_error xs k = Some (d,n) -> validWidth (d,n).
Proof.
  intro At. pose proof (sized_widths start xs H) as Widths.
  rewrite Forall_forall in Widths. apply Widths. eapply nth_error_In. exact At.
Qed.
Lemma sized_label_size start xs (H : SizedLayout start xs) k name n :
  nth_error xs k = Some (Label name,n) -> n = 0%nat.
Proof. exact (sized_width_at start xs H k (Label name) n). Qed.
Lemma sized_instruction_size start xs (H : SizedLayout start xs) k op n :
  nth_error xs k = Some (Instruction op,n) -> (1 <= n <= 15)%nat.
Proof. exact (sized_width_at start xs H k (Instruction op) n). Qed.
Lemma sized_zero_inert start xs (H : SizedLayout start xs) k d :
  nth_error xs k = Some (d,0%nat) -> exists name, d = Label name.
Proof.
  intro At. destruct d as [name|op].
  - exists name. reflexivity.
  - pose proof (sized_instruction_size start xs H k op 0 At). lia.
Qed.
Lemma sized_instruction_not_sentinel start xs (H : SizedLayout start xs) k op n :
  nth_error xs k = Some (Instruction op,n) -> sizedPC start xs k <> W (-1).
Proof.
  intros At Equal. apply (f_equal U) in Equal.
  assert (Sentinel : U (W (-1)) = wordModulus - 1) by (vm_compute; reflexivity).
  rewrite Sentinel, (sized_unsigned start xs H k) in Equal.
  pose proof (sized_instruction_size start xs H k op n At).
  pose proof (size_before_bounds xs (Datatypes.S k)).
  pose proof (size_before_next xs k (Instruction op) n At).
  pose proof (sized_upper start xs H). lia.
Qed.

(** Like Kraken's Executable.labels, select the first occurrence and
    return -1 when no label is present. *)
Fixpoint labelOffset (xs : list sizedDirective) (wanted : string) : option Z :=
  match xs with
  | [] => None
  | (Label name,n) :: rest =>
      if String.eqb name wanted then Some 0
      else option_map (Z.add (Z.of_nat n)) (labelOffset rest wanted)
  | (Instruction _,n) :: rest =>
      option_map (Z.add (Z.of_nat n)) (labelOffset rest wanted)
  end.
Definition sizedLabels start xs name :=
  match labelOffset xs name with Some z => W (start + z) | None => W (-1) end.

Lemma sized_label_in xs k name n :
  nth_error xs k = Some (Label name,n) -> In name (labelNames xs).
Proof.
  revert k. induction xs as [|[d w] xs IH]; intros [|k] At;
    cbn [nth_error] in At; try discriminate.
  - inversion At; subst. now left.
  - destruct d; cbn [labelNames]; [right|]; exact (IH k At).
Qed.
Lemma sized_label_offset xs k name n :
  NoDup (labelNames xs) -> nth_error xs k = Some (Label name,n) ->
  labelOffset xs name = Some (sizeBefore xs k).
Proof.
  revert k. induction xs as [|[d w] xs IH]; intros [|k] Names At;
    cbn [nth_error] in At; try discriminate.
  - inversion At; subst. cbn [labelOffset]. now rewrite String.eqb_refl.
  - destruct d as [other|op]; cbn [labelNames] in Names; cbn [labelOffset sizeBefore].
    + apply NoDup_cons_iff in Names. destruct Names as [Fresh Tail].
      destruct (String.eqb other name) eqn:Same.
      * apply String.eqb_eq in Same. subst other.
        exfalso. exact (Fresh (sized_label_in xs k name n At)).
      * now rewrite (IH k Tail At).
    + now rewrite (IH k Names At).
Qed.

(** Search only instruction starts. A label never shadows an instruction
    at the same address and an interior byte is never an instruction start. *)
Fixpoint instructionAtOffset (xs : list sizedDirective) (z : Z) :
    option (instruction * nat) :=
  match xs with
  | [] => None
  | (Label _,n) :: rest => instructionAtOffset rest (z - Z.of_nat n)
  | (Instruction op,n) :: rest =>
      if Z.eqb z 0 then Some (op,n)
      else instructionAtOffset rest (z - Z.of_nat n)
  end.

Lemma sized_scan_at xs k op n :
  Forall validWidth xs -> nth_error xs k = Some (Instruction op,n) ->
  instructionAtOffset xs (sizeBefore xs k) = Some (op,n).
Proof.
  revert k. induction xs as [|[d w] xs IH]; intros [|k] Widths At;
    cbn [nth_error] in At; try discriminate.
  - inversion At; subst. reflexivity.
  - specialize (IH k (Forall_inv_tail Widths) At).
    assert (Delta : Z.of_nat w + sizeBefore xs k - Z.of_nat w = sizeBefore xs k) by lia.
    destruct d as [name|head]; cbn [instructionAtOffset sizeBefore].
    + rewrite Delta. exact IH.
    + pose proof (Forall_inv Widths) as Width. cbn [validWidth] in Width.
      assert (Later : Z.eqb (Z.of_nat w + sizeBefore xs k) 0 = false).
      { apply Z.eqb_neq. pose proof (size_before_bounds xs k). lia. }
      rewrite Later, Delta. exact IH.
Qed.

Lemma sized_scan_witness xs z op n :
  instructionAtOffset xs z = Some (op,n) ->
  exists k, nth_error xs k = Some (Instruction op,n) /\ z = sizeBefore xs k.
Proof.
  revert z. induction xs as [|[d w] xs IH]; intros z Hit; [discriminate|].
  destruct d as [name|head]; cbn [instructionAtOffset] in Hit.
  - destruct (IH _ Hit) as [k [At Delta]]. exists (Datatypes.S k).
    split; [exact At|]. cbn [sizeBefore]. lia.
  - destruct (Z.eqb z 0) eqn:Here.
    + apply Z.eqb_eq in Here. inversion Hit; subst. exists 0%nat. split; reflexivity.
    + destruct (IH _ Hit) as [k [At Delta]]. exists (Datatypes.S k).
      split; [exact At|]. cbn [sizeBefore]. lia.
Qed.

Definition sizedFetch start xs p :=
  match instructionAtOffset xs (U p - start) with
  | Some (op,n) => Some (op,offset p n)
  | None => None
  end.
Definition sizedExecutable start xs :=
  Executable (sizedLabels start xs) (sizedFetch start xs).

Lemma sized_fetch_at start xs (H : SizedLayout start xs) k op n :
  nth_error xs k = Some (Instruction op,n) ->
  fetch (sizedExecutable start xs) (sizedPC start xs k) =
    Some (op,sizedPC start xs (Datatypes.S k)).
Proof.
  intro At. change (sizedFetch start xs (sizedPC start xs k) =
    Some (op,sizedPC start xs (Datatypes.S k))). unfold sizedFetch.
  rewrite (sized_unsigned start xs H k).
  replace (start + sizeBefore xs k - start) with (sizeBefore xs k) by lia.
  rewrite (sized_scan_at xs k op n (sized_widths start xs H) At).
  now rewrite (sized_pc_next start xs k (Instruction op) n At).
Qed.

Theorem sized_fetch_witness start xs (H : SizedLayout start xs) p op next :
  fetch (sizedExecutable start xs) p = Some (op,next) ->
  exists k n, nth_error xs k = Some (Instruction op,n) /\ (1 <= n <= 15)%nat /\
    p = sizedPC start xs k /\ next = offset p n.
Proof.
  intro Hit. change (sizedFetch start xs p = Some (op,next)) in Hit. unfold sizedFetch in Hit.
  destruct (instructionAtOffset xs (U p - start)) as [[i n]|] eqn:Found; [|discriminate].
  injection Hit as Op Succ. subst op next.
  destruct (sized_scan_witness xs _ i n Found) as [k [At Delta]].
  exists k,n. split; [exact At|].
  split; [exact (sized_instruction_size start xs H k i n At)|].
  split; [|reflexivity]. apply U_injective. rewrite (sized_unsigned start xs H k). lia.
Qed.

Lemma sized_code_nth xs k d : nth_error (sizedCode xs) k = Some d ->
  exists n, nth_error xs k = Some (d,n).
Proof.
  revert k. induction xs as [|[x n] xs IH]; intros [|k] H; try discriminate.
  - change (Some x = Some d) in H. injection H as H. subst x. exists n. reflexivity.
  - exact (IH k H).
Qed.

(** Accept the equality to a separately parsed file as a last argument.
    The executable and address projections reduce without inspecting that
    equality, even when it is an opaque theorem about a large artifact. *)
Definition programHost (program : list directive) start xs
    (H : SizedLayout start xs) (E : sizedCode xs = program) : Host program.
Proof.
  refine (@MakeHost program (sizedExecutable start xs) (sizedPC start xs) _ _ _).
  - intros k op At. rewrite <- E in At.
    destruct (sized_code_nth xs k (Instruction op) At) as [n Located].
    exact (sized_fetch_at start xs H k op n Located).
  - intros k name At. rewrite <- E in At.
    destruct (sized_code_nth xs k (Label name) At) as [n Located].
    change (sizedLabels start xs name = sizedPC start xs k). unfold sizedLabels.
    now rewrite (sized_label_offset xs k name n (sized_names start xs H) Located).
  - intros k name At. rewrite <- E in At.
    destruct (sized_code_nth xs k (Label name) At) as [n Located].
    rewrite (sized_pc_next start xs k (Label name) n Located).
    rewrite (sized_label_size start xs H k name n Located). apply offset_zero.
Defined.
Definition sizedHost start xs (H : SizedLayout start xs) : Host (sizedCode xs) :=
  programHost (sizedCode xs) start xs H eq_refl.

Lemma program_host_executable program start xs H E :
  hostExecutable (programHost program start xs H E) = sizedExecutable start xs.
Proof. reflexivity. Qed.
Lemma program_host_address program start xs H E k :
  addrOf (programHost program start xs H E) k = sizedPC start xs k.
Proof. reflexivity. Qed.

End X64SizedHost.
Print Assumptions X64SizedHost.sized_instruction_not_sentinel.
Print Assumptions X64SizedHost.sized_addr_determines_offset.
Print Assumptions X64SizedHost.sized_zero_inert.
Print Assumptions X64SizedHost.sized_fetch_witness.
Print Assumptions X64SizedHost.programHost.
