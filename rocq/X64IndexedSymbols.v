(** A single global label index is sufficient for every chunk. Its
    keys are symbol spellings. Different keys may share a PC, but no
    spelling may occur twice. Lookup agreement follows from construction
    of the index over the same directive stream as the static host. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64SizedHost X64LabelIndex.
Import ListNotations X64Words X64 X64Parse X64SizedHost X64LabelIndex.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64IndexedSymbols.

Fixpoint entries (base : Z) (xs : list sizedDirective) : list (string * Z) :=
  match xs with
  | [] => []
  | (Label name,n)::rest => (name,base)::entries (base + Z.of_nat n) rest
  | (Instruction _,n)::rest => entries (base + Z.of_nat n) rest
  end.

Lemma entry_names base xs : map fst (entries base xs) = labelNames xs.
Proof.
  revert base. induction xs as [|[d n] rest IH]; intro base; [reflexivity|].
  destruct d; cbn [entries map fst labelNames]; now rewrite IH.
Qed.

Lemma entries_app base xs ys :
  entries base (xs ++ ys) = entries base xs ++ entries (base + totalBytes xs) ys.
Proof.
  revert base. induction xs as [|[d n] rest IH]; intro base.
  - cbn [app entries totalBytes]. now rewrite Z.add_0_r.
  - destruct d; cbn [entries totalBytes app]; now rewrite IH, Z.add_assoc.
Qed.

Lemma entry_at base xs name value :
  In (name,value) (entries base xs) ->
  exists k n, nth_error xs k = Some (Label name,n) /\
    value = base + sizeBefore xs k.
Proof.
  revert base. induction xs as [|[d n] rest IH]; intros base At; [contradiction|].
  assert (Tail : In (name,value) (entries (base + Z.of_nat n) rest) ->
    exists k w, nth_error ((d,n)::rest) k = Some (Label name,w) /\
      value = base + sizeBefore ((d,n)::rest) k).
  { intro Member. destruct (IH _ Member) as [k [w [Found Addr]]].
    exists (Datatypes.S k),w. split; [exact Found|].
    cbn [sizeBefore]. lia. }
  destruct d as [label|op]; [|exact (Tail At)].
  destruct At as [Here|Later]; [|exact (Tail Later)].
  injection Here as Name Value. subst label value.
  exists O,n. split; [reflexivity|]. cbn [sizeBefore]. lia.
Qed.

Lemma label_entry base xs name off :
  labelOffset xs name = Some off -> In (name,base + off) (entries base xs).
Proof.
  revert base off. induction xs as [|[d n] rest IH]; intros base off Found; [discriminate|].
  assert (Tail : option_map (Z.add (Z.of_nat n)) (labelOffset rest name) = Some off ->
      In (name,base + off) (entries (base + Z.of_nat n) rest)).
  { destruct (labelOffset rest name) as [delta|] eqn:Look; [|discriminate].
    cbn [option_map]. intro E. injection E as E. subst off.
    rewrite Z.add_assoc. apply IH. reflexivity. }
  destruct d as [label|op]; [|exact (Tail Found)].
  cbn [labelOffset] in Found. destruct (String.eqb label name) eqn:Same.
  - apply String.eqb_eq in Same. subst label. injection Found as Found. subst off.
    rewrite Z.add_0_r. now left.
  - right. exact (Tail Found).
Qed.

Definition indexedLabels start t name :=
  match get name t with Some delta => W (start + delta) | None => W (-1) end.

Theorem index_agrees xs t :
  build (entries 0 xs) = Some t ->
  NoDup (labelNames xs) /\
  forall start name, indexedLabels start t name = sizedLabels start xs name.
Proof.
  intro Built. destruct (build_ok _ _ Built) as [Names Lookup].
  rewrite entry_names in Names. split; [exact Names|].
  intros start name. unfold indexedLabels, sizedLabels.
  destruct (get name t) as [z|] eqn:Index.
  - apply (proj1 (Lookup name z)) in Index.
    destruct (entry_at _ _ _ _ Index) as [k [n [Here Value]]].
    rewrite (sized_label_offset xs k name n Names Here). now rewrite Value, Z.add_0_l.
  - destruct (labelOffset xs name) as [off|] eqn:Present; [|reflexivity].
    pose proof (label_entry 0 xs name off Present) as Member.
    apply (proj2 (Lookup name _)) in Member. congruence.
Qed.

End X64IndexedSymbols.
Print Assumptions X64IndexedSymbols.index_agrees.
