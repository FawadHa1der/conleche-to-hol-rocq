(** All decoded code blocks, formats and ELF import records needed by
    the caller. The reason messages are in tag order in the source.
    Their order in the file is unrelated to their tags. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64ELFMapping X64ELFSparse X64ELFMainCall
  X64MainTail X64PrintGuard X64OutputBytes X64OutputLiterals X64OutputData
  X64CallerBytes X64PLTImage X64PLTSymbols.
Import ListNotations X64Words X64ELFMapping X64ELFSparse X64ELFMainCall
  X64MainTail X64PrintGuard X64OutputBytes X64OutputLiterals X64OutputData
  X64CallerBytes X64PLTImage X64PLTSymbols.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ELFRequestPieces.

Definition codePieces : list piece :=
  [(1494948,mainCall); (1494953,continuation); (1495712,guard);
   (1494775,selectText); (1494933,serialText); (1495731,outputText);
   (1494802,phaseAText)].

Definition importPieces : list piece :=
  [(2629360,printfJump); (2629536,putsJump);
   (1152,printfSymbol); (1440,putsSymbol); (1822,printfName); (1921,putsName);
   (1498,versionIndex); (1522,versionIndex); (1524,needRecord);
   (1926,libcName); (1936,glibc225)].

(** Row zero already supplies the terminating NUL at offset 4286. *)
Definition formatPieces : list piece :=
  [(10639,terminated acceptText); (11070,terminated exhaustText);
   (4713,terminated okText); (4051,terminated rejectText);
   (10259,terminated declineText); (4241,terminated errorText);
   (11080,terminated colonText)].

Fixpoint rowPieces (i : nat) (rs : list reasonRow) : list piece :=
  match rs with
  | [] => []
  | r :: tail =>
    (1454308 + 4 * Z.of_nat i, dispBytes r) ::
    (position r, terminated (message r)) :: rowPieces (Datatypes.S i) tail
  end.

Definition pieces := codePieces ++ importPieces ++ formatPieces ++ rowPieces 0 rows.

(** A single linear pass after sorting, on 345 short pieces. No
    evaluation of the 1,132,694-byte text or 1,441,908-byte pins. *)
Lemma layout : checked pieces = true.
Proof. vm_compute. reflexivity. Qed.

Definition CodeAt f :=
  FileAt f 1494948 mainCall /\ FileAt f 1494953 continuation /\ FileAt f 1495712 guard /\
  FileAt f 1494775 selectText /\ FileAt f 1494933 serialText /\ FileAt f 1495731 outputText /\
  FileAt f 1494802 phaseAText.

Definition RowAt f i r :=
  FileAt f (1454308 + 4 * Z.of_nat i) (dispBytes r) /\
  FileAt f (position r) (terminated (message r)).

Lemma row_spec f start rs :
  Forall (Present f) (rowPieces start rs) <->
  forall i r, nth_error rs i = Some r -> RowAt f (start+i)%nat r.
Proof.
  revert start. induction rs as [|r tail IH]; intro start.
  - split; [intros _ [|i] v E; discriminate E|intro; constructor].
  - cbn [rowPieces]. rewrite !Forall_cons_iff, IH. split.
    + intros (D & M & Later) [|i] v Hit.
      * cbn [nth_error] in Hit. injection Hit as E. subst v.
        rewrite Nat.add_0_r. exact (conj D M).
      * replace (start+Datatypes.S i)%nat with (Datatypes.S start+i)%nat by lia.
        exact (Later i v Hit).
    + intro All. pose proof (All O r eq_refl) as First. rewrite Nat.add_0_r in First.
      split; [exact (proj1 First)|]. split; [exact (proj2 First)|].
      intros i v Hit. replace (Datatypes.S start+i)%nat with (start+Datatypes.S i)%nat by lia.
      exact (All (Datatypes.S i) v Hit).
Qed.

Lemma empty_row : nth_error rows O = Some (Row 4286 0 emptyText).
Proof. reflexivity. Qed.

Local Opaque rows.
Lemma data_spec f :
  Forall (Present f) formatPieces /\ Forall (Present f) (rowPieces 0 rows) <-> DataFile f.
Proof.
  rewrite row_spec. split.
  - intros [Formats All].
    unfold formatPieces in Formats.
    rewrite !Forall_cons_iff in Formats.
    destruct Formats as (A & E & Oke & R & D & Err & C & _).
    constructor; [exact A|exact E|exact Oke|exact R|exact D|exact Err|
      exact (proj2 (All O _ empty_row))|exact C|exact All].
  - intros [A E Oke R D Err _ C All]. split; [|exact All].
    unfold formatPieces. rewrite !Forall_cons_iff, Forall_nil_iff.
    exact (conj A (conj E (conj Oke (conj R (conj D (conj Err (conj C I))))))).
Qed.

Local Lemma finish_and (P : Prop) : P /\ True <-> P.
Proof. split; [apply proj1|intro A; exact (conj A I)]. Qed.

Theorem pieces_spec f :
  Forall (Present f) pieces <-> CodeAt f /\ (PLTFile f /\ SymbolFile f) /\ DataFile f.
Proof.
  unfold pieces. rewrite !Forall_app, data_spec.
  assert (Code : Forall (Present f) codePieces <-> CodeAt f).
  { unfold codePieces. rewrite !Forall_cons_iff, Forall_nil_iff, finish_and. reflexivity. }
  assert (Imports : Forall (Present f) importPieces <-> PLTFile f /\ SymbolFile f).
  { unfold importPieces. rewrite !Forall_cons_iff, Forall_nil_iff, finish_and.
    split.
    - intros [A [B R]]. exact (conj (conj A B) R).
    - intros [[A B] R]. exact (conj A (conj B R)). }
  now rewrite Code,Imports.
Qed.

End X64ELFRequestPieces.
Print Assumptions X64ELFRequestPieces.layout X64ELFRequestPieces.pieces_spec.
