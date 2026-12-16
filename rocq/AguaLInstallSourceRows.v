(** The rows prepared from the parsed state and the dispatcher reads
    refer to the same array before the installation fold. No assumption
    about preservation of scratch expressions is needed to identify
    these two declaration fields. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax Frontend X64Words AguaL
  AguaLPreparedSourceRows AguaLInstallRowReads AguaLInstallationCount
  AguaLInstallFoldOrdered AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLPreparedSourceRows
  AguaLInstallRowReads AguaLInstallationCount AguaLInstallFoldOrdered.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInstallSourceRows.

Local Opaque AguaCheckerSourceProgram preparedDecls U W exec invoke.

Definition Reads k s last user levels raw :=
  let len := List.length (preparedDecls user) in
  exists pins pinned acc folded packed compacted,
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "intern_all_pins" [] s = Ok (pins,pinned) /\
    table (heap pinned) = table (heap s) /\
    ld64 (heap pinned) (tier0 67) (W 0) = Ok (W (Z.of_nat len)) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "install_fold_go" [W 0;W (Z.of_nat len);W 0]
      (setLoc (setLocs pinned [2%nat] pins) 3 (W (Z.of_nat len))) = Ok ([acc],folded) /\
    Ordered AguaCheckerSourceProgram "install_decl_step" 0 len (W 0)
      (heap pinned) acc (heap folded) /\
    (forall i d, nth_error (preparedDecls user) i = Some d <->
      Row levels (heap s) raw i d /\ AtIndex (heap s) i len acc (heap folded)) /\
    (forall d, In d (st_decls user) ->
      exists i, Row levels (heap s) raw i d /\ AtIndex (heap s) i len acc (heap folded)) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "par_compact" [acc;locals folded 0] (setLocs folded [4%nat] [acc]) = Ok (packed,compacted) /\
    last = setLocs compacted [2%nat] packed.

Theorem source_reads user levels raw k s last :
  SourceRows user levels (heap s) raw ->
  Traversal k s last (List.length (preparedDecls user)) ->
  Reads k s last user levels raw.
Proof.
  intros [_ [Rows [Users _]]]
    (pins & pinned & acc & folded & packed & compacted & Intern & Count &
      Fold & Order & _ & Compact & Last).
  pose proof (preserved _ "intern_all_pins" _ _ _ _ eq_refl Intern) as Same.
  pose proof (ordered_reads _ _ _ _ _ _ _ Order Same) as Every.
  assert (Link : forall i d, nth_error (preparedDecls user) i = Some d <->
    Row levels (heap s) raw i d /\
    AtIndex (heap s) i (List.length (preparedDecls user)) acc (heap folded)).
  { intros i d. split.
    - intro At. split; [exact (proj1 (Rows i d) At)|].
      apply Every. split; [lia|].
      apply nth_error_Some. rewrite At. discriminate.
    - intros [R _]. exact (proj2 (Rows i d) R). }
  exists pins,pinned,acc,folded,packed,compacted.
  split; [exact Intern|]. split; [exact Same|]. split; [exact Count|].
  split; [exact Fold|]. split; [exact Order|]. split; [exact Link|].
  split; [|exact (conj Compact Last)].
  intros d Member. destruct (Users d Member) as [i R].
  exists i. exact (proj1 (Link i d) (proj2 (Rows i d) R)).
Qed.

End AguaLInstallSourceRows.
Print Assumptions AguaLInstallSourceRows.source_reads.
