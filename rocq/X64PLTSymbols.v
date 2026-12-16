(** Identify the two imports in the file's own RELA, dynamic, symbol,
    version and string tables. This identifies the requested symbols.
    It imposes no constraint on the resolver's returned addresses. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64CheckerELFBytes X64ELFSegments
  X64ELFRelocations X64ELFMapping X64ELFContent X64OutputSteps
  X64PLTImage X64PLTDispatch.
Import ListNotations X64Words X64 X64CheckerELFBytes X64ELFSegments
  X64ELFRelocations X64ELFMapping X64ELFContent X64OutputSteps
  X64PLTImage X64PLTDispatch.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64PLTSymbols.

Definition printfSymbol := [B 186; B 0; B 0; B 0; B 18; B 0; B 0; B 0;
  B 0; B 0; B 0; B 0; B 0; B 0; B 0; B 0;
  B 0; B 0; B 0; B 0; B 0; B 0; B 0; B 0].
Definition putsSymbol := [B 29; B 1; B 0; B 0; B 18; B 0; B 0; B 0;
  B 0; B 0; B 0; B 0; B 0; B 0; B 0; B 0;
  B 0; B 0; B 0; B 0; B 0; B 0; B 0; B 0].
Definition printfName := [B 112; B 114; B 105; B 110; B 116; B 102; B 0].
Definition putsName := [B 112; B 117; B 116; B 115; B 0].
Definition versionIndex := [B 3; B 0].
Definition needRecord := [B 1; B 0; B 4; B 0; B 34; B 1; B 0; B 0;
  B 16; B 0; B 0; B 0; B 0; B 0; B 0; B 0;
  B 117; B 26; B 105; B 9; B 0; B 0; B 3; B 0;
  B 44; B 1; B 0; B 0; B 16; B 0; B 0; B 0].
Definition libcName := [B 108; B 105; B 98; B 99; B 46; B 115; B 111; B 46; B 54; B 0].
Definition glibc225 := [B 71; B 76; B 73; B 66; B 67; B 95; B 50; B 46; B 50; B 46; B 53; B 0].

Definition SymbolFile f :=
  FileAt f 1152 printfSymbol /\ FileAt f 1440 putsSymbol /\
  FileAt f 1822 printfName /\ FileAt f 1921 putsName /\
  FileAt f 1498 versionIndex /\ FileAt f 1522 versionIndex /\
  FileAt f 1524 needRecord /\ FileAt f 1926 libcName /\ FileAt f 1936 glibc225.

Definition fileDyn f := dynamicEntries (region f 2629568 416).
Definition fileRela f := relaEntries (region f 1984 840).
Definition Tables f :=
  let tag := fun t => dynamicValue t (fileDyn f) in
  tag 1 = Some 290 /\ tag 6 = Some 744 /\ tag 11 = Some 24 /\
  tag 5 = Some 1636 /\ tag 10 = Some 345 /\
  tag 1879048176 = Some 1464 /\ tag 1879048190 = Some 1524 /\ tag 1879048191 = Some 1 /\
  tag 23 = Some 2200 /\ tag 2 = Some 624 /\ tag 20 = Some 7 /\
  tag 7 = Some 1984 /\ tag 8 = Some 216 /\ tag 9 = Some 24.

Lemma region_size f p n xs :
  Z.of_nat (List.length xs) = Z.of_nat n ->
  FileAt f p xs -> region f p n = xs.
Proof. intro Length. apply Nat2Z.inj in Length. subst n. apply region_exact. Qed.

Lemma symbol_tables f text :
  CheckerFile f text -> Tables f /\ fileRela f = relaEntries relas.
Proof.
  intro FileOK. split.
  - unfold Tables, fileDyn.
    rewrite (region_size f 2629568 416 dynamic dynamic_length (file_dynamic _ _ FileOK)),
      (proj2 (checkDynamic_sound dynamic checker_dynamic_table)).
    vm_compute. repeat split; reflexivity.
  - unfold fileRela. rewrite (region_size f 1984 840 relas relas_length (file_relas _ _ FileOK)).
    reflexivity.
Qed.

Definition Versions f :=
  let need := region f 1524 32 in
  field need 0 2 = 1 /\ field need 2 2 = 4 /\ field need 4 4 = 290 /\
  field need 8 4 = 16 /\ field need 12 4 = 0 /\
  field need 20 2 = 0 /\ field need 22 2 = 3 /\ field need 24 4 = 300 /\
  FileAt f (1636 + field need 4 4) libcName /\
  FileAt f (1636 + field need 24 4) glibc225.

Definition ImportAt f pointer id row name :=
  let symbol := region f (744 + 24*id) 24 in
  nth_error (fileRela f) (9+row)%nat = Some (Rela pointer 7 id 0) /\
  (row < 26)%nat /\ 0 < id < 30 /\
  field symbol 4 1 = 18 /\ field symbol 5 1 = 0 /\ field symbol 6 2 = 0 /\
  field symbol 8 8 = 0 /\ field symbol 16 8 = 0 /\
  field (region f (1464 + 2*id) 2) 0 2 = 3 /\
  0 <= field symbol 0 4 /\ field symbol 0 4 + Z.of_nat (List.length name) <= 345 /\
  FileAt f (1636 + field symbol 0 4) name.

Theorem output_imports f text :
  CheckerFile f text -> SymbolFile f ->
  Tables f /\ Versions f /\
  ImportAt f 2642472 17 14 printfName /\ ImportAt f 2642560 29 25 putsName.
Proof.
  intros FileOK (F & P & FN & PN & FV & PV & Need & Lib & Version).
  destruct (symbol_tables _ _ FileOK) as [Tags Relas].
  destruct output_rows as [RF RP]. split; [exact Tags|]. split.
  - unfold Versions. cbv beta zeta. rewrite (region_size f 1524 32 needRecord eq_refl Need).
    do 8 (split; [reflexivity|]). exact (conj Lib Version).
  - split.
    + unfold ImportAt. cbv beta zeta. rewrite Relas.
      rewrite (region_size f (744+24*17) 24 printfSymbol eq_refl F),
        (region_size f (1464+2*17) 2 versionIndex eq_refl FV).
      split; [exact RF|]. split; [lia|]. split; [lia|].
      do 6 (split; [reflexivity|]).
      split; [change (0 <= 186); lia|]. split; [change (186 + 7 <= 345); lia|exact FN].
    + unfold ImportAt. cbv beta zeta. rewrite Relas.
      rewrite (region_size f (744+24*29) 24 putsSymbol eq_refl P),
        (region_size f (1464+2*29) 2 versionIndex eq_refl PV).
      split; [exact RP|]. split; [lia|]. split; [lia|].
      do 6 (split; [reflexivity|]).
      split; [change (0 <= 285); lia|]. split; [change (285 + 5 <= 345); lia|exact PN].
Qed.

Theorem dispatch_import f text b value d out :
  CheckerFile f text -> SymbolFile f ->
  PLTLoaded b value (dmem (machine out)) ->
  Tables f /\ Versions f /\
  ImportAt f (slot d) (if usesPuts d then 29 else 17)
    (if usesPuts d then 25%nat else 14%nat)
    (if usesPuts d then putsName else printfName) /\
  load 8 (dmem (machine out)) (site b (slot d)) =
    Some (U (pc (dispatched value d out))).
Proof.
  intros FileOK Names Loaded.
  destruct (output_imports _ _ FileOK Names) as (Tags & Version & F & P).
  split; [exact Tags|]. split; [exact Version|]. split.
  - unfold slot. destruct (usesPuts d); assumption.
  - exact (slot_pointer b value d out Loaded).
Qed.

End X64PLTSymbols.
Print Assumptions X64PLTSymbols.output_imports X64PLTSymbols.dispatch_import.
