(** Recover the precise four input words and nonzero answer of the
    canonical list comparison, including the preceding pin conversion.
    An early successful return from and_pin_ok must have missed every
    decoded member name. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import Syntax X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaMemory AguaLArenaNameGraph AguaLArenaNameStores AguaLReadOnlyCalls
  AguaLErecCiWrites AguaLFrontInductiveInstallMap AguaLFrontInductiveRowMeaning
  AguaCheckerSourceProgram AguaLPendingPinGuard AguaLPendingPinFrame
  AguaLPendingInstallFrame AguaLPendingRowPersistent AguaLPendingAndNames AguaLPendingAndVector.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
  AguaLArenaNameGraph AguaLArenaNameStores AguaLErecCiWrites AguaLFrontInductiveInstallMap
  AguaLFrontInductiveRowMeaning AguaLPendingPinGuard AguaLPendingInstallFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingAndCompare.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram invoke W U X64Words.eqb ld64 add mul simple.

Definition Compared k i s t :=
  exists blocks packed table ready rom pinned answers last,
    invoke P (exec P k) "ind_block_to_erec" [i] s = Ok (blocks,packed) /\
    invoke P (exec P k) "er_to_iw" [hd (W 0) blocks;hd (W 0) (tl blocks)]
      (setLocs packed [7%nat;8%nat] blocks) = Ok (table,ready) /\
    invoke P (exec P k) "rom_and_pin" []
      (setLocs ready [9%nat;10%nat] table) = Ok (rom,pinned) /\
    invoke P (exec P k) "canon_eq_list"
      [hd (W 0) table;hd (W 0) (tl table);hd (W 0) rom;hd (W 0) (tl rom)]
      (setLocs pinned [11%nat;12%nat] rom) = Ok (answers,last) /\
    hd (W 0) answers <> W 0 /\ t = heap last.

Lemma compare_yes k s sig t :
  step P (exec P k) (Seq compareBlock simple) s = Ok (sig,t) ->
  hd (W 0) (retVal sig) <> W 0 -> Compared k (locals s 0) s (heap t).
Proof.
  intros Run Pass. cbn [compareBlock step evalArgs evalE bind] in Run.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "ind_block_to_erec" [locals s 0%nat] s) as [[blocks packed]|err] eqn:Ind;
    cbn [bind step evalArgs evalE] in Run; [|discriminate].
  set (copier := setLocs packed [7%nat;8%nat] blocks) in *.
  assert (Seven : locals copier 7 = hd (W 0) blocks) by reflexivity.
  assert (Eight : locals copier 8 = hd (W 0) (tl blocks)) by reflexivity.
  rewrite Seven, Eight in Run.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "er_to_iw" [hd (W 0) blocks; hd (W 0) (tl blocks)]
    copier) as [[table ready]|err] eqn:Copy;
    cbn [bind step evalArgs evalE] in Run; [|discriminate].
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "rom_and_pin" [] (setLocs ready [9%nat;10%nat] table)) as [[rom pinned]|err] eqn:Rom;
    cbn [bind step evalArgs evalE] in Run; [|discriminate].
  set (site := setLocs pinned [11%nat;12%nat] rom) in *.
  set (args := [locals site 9%nat;locals site 10%nat;locals site 11%nat;locals site 12%nat]) in *.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "canon_eq_list" args site) as [[answers last]|err] eqn:Canon;
    cbn [bind step evalArgs evalE] in Run; [|discriminate].
  injection Run as Signal Final. subst t.
  subst sig.
  assert (Back : locals pinned = locals (setLocs ready [9%nat;10%nat] table))
    by exact (@invoke_locals _ _ _ _ _ _ _ Rom).
  assert (Inputs : args =
    [hd (W 0) table;hd (W 0) (tl table);hd (W 0) rom;hd (W 0) (tl rom)]).
  { change ([locals pinned 9%nat;locals pinned 10%nat;hd (W 0) rom;hd (W 0) (tl rom)] =
      [hd (W 0) table;hd (W 0) (tl table);hd (W 0) rom;hd (W 0) (tl rom)]).
    rewrite Back. reflexivity. }
  rewrite Inputs in Canon.
  exists blocks,packed,table,ready,rom,pinned,answers,last.
  split; [exact Ind|]. split; [exact Copy|]. split; [exact Rom|]. split; [exact Canon|].
  split; [exact Pass|reflexivity].
Qed.

Definition Positive k i m t :=
  exists start, heap start = m /\ Compared k i start t.

Local Opaque compareBlock.
Lemma block_yes graph levels base lower infos params k s sig t :
  NameStores graph base -> nameScratchOpen graph = false -> AguaLPendingAndNames.Pins base ->
  Live base (heap s) -> PermanentIndRow levels base (locals s 0) lower infos params ->
  AguaLPendingAndVector.named infos = true ->
  step P (exec P k) (Seq block simple) s = Ok (sig,t) ->
  hd (W 0) (retVal sig) <> W 0 ->
  params = 2%nat /\ Positive k (locals s 0) (heap s) (heap t).
Proof.
  intros Stores Closed Reserved Kept (offset & count & param & Row & Size & Params & Vec)
    HasName Run Pass.
  rewrite AguaLPendingRowPersistent.row_words in Row.
  assert (Offset : declWord base (locals s 0) 3 = offset)
    by exact (f_equal (fun xs => nth 2 xs (W 0)) Row).
  assert (Count : declWord base (locals s 0) 4 = count)
    by exact (f_equal (fun xs => nth 3 xs (W 0)) Row).
  assert (Param : declWord base (locals s 0) 5 = param)
    by exact (f_equal (fun xs => nth 4 xs (W 0)) Row).
  cbn [block field step evalArgs evalE evalBin bind] in Run.
  destruct (ld64 (heap s) (tier0 67) (add (W 3) (mul (W 8) (locals s 0%nat))))
    as [off|err] eqn:Off;
    cbn [step evalArgs evalE evalBin bind heap locals setLoc Nat.eqb] in Run; [|discriminate].
  destruct (ld64 (heap s) (tier0 67) (add (W 4) (mul (W 8) (locals s 0%nat))))
    as [len|err] eqn:Len;
    cbn [step evalArgs evalE bind heap locals setLoc Nat.eqb] in Run; [|discriminate].
  set (site := setLoc (setLoc s 3 off) 4 len) in *.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "and_block_named" [off;len] site) as [[results next]|err] eqn:Name;
    cbn [bind] in Run; [|discriminate].
  pose proof (AguaLReadOnlyCalls.read_only_call namedOnly AguaCheckerSourceProgram k
    "and_block_named" _ _ _ _ (AguaLReadOnlyCalls.read_only_program_closed _ _ named_checked)
    eq_refl Name) as Same. subst next.
  set (checked := setLocs site [5%nat] results) in *.
  assert (Five : locals checked 5 = hd (W 0) results) by reflexivity.
  assert (Zero : locals checked 0 = locals s 0) by reflexivity.
  assert (Heap : heap checked = heap s) by reflexivity.
  cbn [step evalC evalE evalCmp bind] in Run. rewrite Five in Run.
  destruct (X64Words.eqb (hd (W 0) results) (W 0)) eqn:Seen;
    cbn [step evalArgs evalE evalBin bind] in Run.
  - apply X64Words.eqb_spec in Seen.
    assert (Start : off = offset).
    { exact (eq_trans (AguaLPendingPinFrame.field _ _ _ _ (proj1 Kept) Off) Offset). }
    assert (Length : len = count).
    { exact (eq_trans (AguaLPendingPinFrame.field _ _ _ _ (proj1 Kept) Len) Count). }
    rewrite Start, Length in Name.
    pose proof (AguaLPendingAndVector.unseen graph levels base lower infos
      Stores Closed Reserved offset count k site results site Kept Vec Size Name Seen) as Miss.
    rewrite HasName in Miss. discriminate.
  - rewrite Heap, Zero in Run.
    destruct (ld64 (heap s) (tier0 67) (add (W 5) (mul (W 8) (locals s 0%nat))))
      as [kind|err] eqn:Kind;
      cbn [step evalC evalE evalCmp bind setLoc locals Nat.eqb] in Run; [|discriminate].
    destruct (X64Words.eqb kind (W 2)) eqn:TypeTest;
      cbn [negb step evalArgs evalE bind] in Run.
    + apply X64Words.eqb_spec in TypeTest. subst kind. split.
      * assert (Eq : W 2 = param).
        { exact (eq_trans (AguaLPendingPinFrame.field _ _ _ _ (proj1 Kept) Kind) Param). }
        rewrite <- Eq, U_W in Params. apply Nat2Z.inj. symmetry. exact Params.
      * exists (setLoc checked 6 (W 2)). split; [reflexivity|].
        exact (compare_yes k (setLoc checked 6 (W 2)) sig t Run Pass).
    + injection Run as Signal Final. subst sig. exfalso. apply Pass. reflexivity.
Qed.

Local Opaque block.
Theorem guard_yes graph levels base lower infos params fuel i s values t :
  NameStores graph base -> nameScratchOpen graph = false -> AguaLPendingAndNames.Pins base ->
  Live base (heap s) -> PermanentIndRow levels base i lower infos params ->
  AguaLPendingAndVector.named infos = true ->
  invoke P (exec P fuel) "and_pin_ok" [i] s = Ok (values,t) -> hd (W 0) values <> W 0 ->
  params = 2%nat /\ exists k, fuel = Datatypes.S k /\ Positive k i (heap s) (heap t).
Proof.
  intros Stores Closed Reserved Kept Ind HasName Call Pass.
  destruct (@invoke_body _ _ _ _ _ _ _ _ lookup_guard Call)
    as (sig & last & Run & Values & Final).
  rewrite Values in Pass.
  destruct fuel as [|k]; [discriminate|]. rewrite exec_unroll in Run.
  cbn [body guardBody field step evalC evalE evalCmp bind heap] in Run.
  destruct (ld64 (heap s) (tier0 128) (W 0)) as [pin|err];
    cbn [bind] in Run; [|discriminate].
  destruct (X64Words.eqb pin (W 0));
    cbn [step evalE evalBin bind heap locals localsInit nth] in Run; [discriminate|].
  destruct (ld64 (heap s) (tier0 67) (add (W 1) (mul (W 8) i)))
    as [tag|err] eqn:Tag; cbn [step evalC evalE evalCmp bind locals setLoc Nat.eqb] in Run;
    [|discriminate].
  set (site := setLoc (State (heap s) (localsInit [i])) 2 tag) in *.
  destruct (X64Words.eqb tag (W 6)) eqn:Six; cbn [bind step] in Run.
  - destruct (block_yes graph levels base lower infos params k site sig last
      Stores Closed Reserved Kept Ind HasName Run Pass) as [Size Trace].
    split; [exact Size|]. exists k. split; [reflexivity|]. rewrite Final. exact Trace.
  - destruct Ind as (off & count & param & Row & _).
    rewrite AguaLPendingRowPersistent.row_words in Row.
    assert (Is : declWord base i 1 = W 6) by exact (f_equal (hd (W 0)) Row).
    exfalso. apply (proj1 (X64Words.eqb_false _ _) Six).
    exact (eq_trans (AguaLPendingPinFrame.field _ _ _ _ (proj1 Kept) Tag) Is).
Qed.
End AguaLPendingAndCompare.
