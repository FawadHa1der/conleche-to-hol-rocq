(** A checked direct branch has a present label in the global index.
    Its stored offset survives an arbitrary load bias.
    Nonbranches need no target and are excluded by transfer. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64SizedHost X64SizedImage
  X64ImageBlock X64LinkedBlocks X64LabelIndex X64IndexedSymbols X64IndexedBlocks
  X64DecodeRebase.
Import X64Words X64 X64Parse X64SizedHost X64SizedImage X64ImageBlock
  X64LinkedBlocks X64LabelIndex X64IndexedSymbols X64IndexedBlocks.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RebaseSymbols.

Lemma transfer_present t op :
  X64DecodeRebase.transfer op = true -> targetExists t op = true ->
  exists z, get (targetName op) t = Some z.
Proof.
  intro Direct.
  assert (Test : targetExists t op =
    match get (targetName op) t with Some _ => true | None => false end).
  { destruct op; cbn [X64DecodeRebase.transfer] in Direct; try discriminate; reflexivity. }
  rewrite Test. destruct (get (targetName op) t) as [z|]; [|discriminate].
  intro. exists z. reflexivity.
Qed.

Lemma verified_target start t pos bs :
  VerifiedBlocks start t pos bs ->
  forall op n, In (Instruction op,n) (sizedProgram bs) -> targetExists t op = true.
Proof.
  intro Blocks. induction Blocks as [pos|pos b rest Valid Targets Rest IH].
  - intros op n Member. contradiction.
  - intros op n Member. cbn [sizedProgram] in Member.
    apply in_app_iff in Member as [Here|Later]; [|exact (IH op n Later)].
    unfold sizes, blockLayout in Here. apply in_combine_l in Here.
    unfold targetsOK in Targets.
    apply forallb_forall with (x := Instruction op) in Targets; [|exact Here].
    cbn [targetOK] in Targets. apply andb_true_iff in Targets as [Exists _].
    exact Exists.
Qed.

Theorem resolved_branches start xs t pos bs :
  build (entries 0 xs) = Some t -> VerifiedBlocks start t pos bs ->
  forall k op n, nth_error (sizedProgram bs) k = Some (Instruction op,n) ->
    X64DecodeRebase.transfer op = true ->
    exists z, get (targetName op) t = Some z.
Proof.
  intros _ Blocks k op n At Direct. apply nth_error_In in At.
  exact (transfer_present t op Direct (verified_target start t pos bs Blocks op n At)).
Qed.

Theorem shifted_target start xs t name bias z :
  build (entries 0 xs) = Some t -> get name t = Some z ->
  sizedLabels (start + bias) xs name = W (U (sizedLabels start xs name) + bias).
Proof.
  intros Index Present. pose proof (proj2 (index_agrees xs t Index)) as Lookup.
  rewrite <- (Lookup (start + bias) name), <- (Lookup start name).
  unfold indexedLabels. rewrite Present, U_W, W_add_mod. f_equal. lia.
Qed.

End X64RebaseSymbols.
Print Assumptions X64RebaseSymbols.resolved_branches.
Print Assumptions X64RebaseSymbols.shifted_target.
