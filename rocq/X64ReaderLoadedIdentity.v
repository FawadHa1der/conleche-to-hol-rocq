(** A single finite identity suffices to use the original ELF. The
    transfer needs no equality between functions or observations of
    bytes before offset zero or beyond the end of the file. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64ELFMapping X64ELFSparse
  X64ELFRequestPieces X64CallerBytes X64OutputServiceModel
  AguaLELFWholeImage AguaLCheckerImage AguaLELFPrintRequest
  AguaLELFRequestImage AguaCheckerInlinedData
  X64ReaderLoadedReturn X64ReaderLoadedPins X64ReaderLoadedFile.
Import X64Words X64ELFMapping X64ELFSparse X64ELFRequestPieces
  X64CallerBytes X64OutputServiceModel AguaLELFWholeImage
  AguaLCheckerImage AguaLELFRequestImage
  X64ReaderLoadedReturn X64ReaderLoadedPins X64ReaderLoadedFile.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64ReaderLoadedIdentity.

Local Opaque checkerText pieces AguaCheckerInlinedData0001 linked.

Definition EqualFile (g f : file) :=
  extent g = extent f /\
  forall p, 0 <= p < extent g -> octet g p = octet f p.

Lemma move_at g f pos xs :
  EqualFile g f -> FileAt g pos xs -> FileAt f pos xs.
Proof.
  intros [Size Same] [Start [Finish Read]]. split; [exact Start|].
  split; [rewrite <- Size; exact Finish|]. intros i x Hit.
  assert (Upper : (i < List.length xs)%nat).
  { apply nth_error_Some. rewrite Hit. discriminate. }
  apply Nat2Z.inj_lt in Upper. rewrite <- Same by lia. exact (Read i x Hit).
Qed.

Lemma move_checker g f text :
  EqualFile g f -> CheckerFile g text -> CheckerFile f text.
Proof.
  intros Same [Length H D R T]. constructor.
  - rewrite <- (proj1 Same). exact Length.
  - exact (move_at _ _ _ _ Same H).
  - exact (move_at _ _ _ _ Same D).
  - exact (move_at _ _ _ _ Same R).
  - exact (move_at _ _ _ _ Same T).
Qed.

Lemma move_image g f :
  EqualFile g f ->
  AguaLELFPrintRequest.Image g -> FileAt g 1494802 phaseAText ->
  AguaLELFPrintRequest.Image f /\ FileAt f 1494802 phaseAText.
Proof.
  intros Same ([Binary Call Tail Guard] & Select & Serial & Output & PLT & Symbols & DataOK) Phase.
  assert (Old : Forall (Present g) pieces).
  { apply pieces_spec. split.
    - exact (conj Call (conj Tail (conj Guard (conj Select (conj Serial (conj Output Phase)))))).
    - exact (conj (conj PLT Symbols) DataOK). }
  assert (New : Forall (Present f) pieces).
  { apply Forall_forall. intros x Here.
    apply Forall_forall with (x:=x) in Old; [|exact Here].
    exact (move_at _ _ (fst x) (snd x) Same Old). }
  destruct (proj1 (pieces_spec _) New) as
    ((A & B & C & D & E & F & G) & [I J] & K).
  split; [|exact G]. split.
  - constructor; [exact (move_checker _ _ _ Same Binary)|exact A|exact B|exact C].
  - exact (conj D (conj E (conj F (conj I (conj J K))))).
Qed.

Theorem reconstructs f :
  EqualFile (assemble f) f <->
  AguaLELFPrintRequest.Image f /\ FileAt f 1494802 phaseAText /\
  FileAt f 12400 AguaCheckerInlinedData0001.
Proof.
  split.
  - intro Same. destruct (linked_image (octet (withHeader f))) as [Img Phase].
    destruct (move_image _ _ Same Img Phase) as [Good PhaseOK].
    exact (conj Good (conj PhaseOK (move_at _ _ _ _ Same (assembled_header f)))).
  - intros [Good [Phase Header]].
    assert (Length : extent f = extent (withHeader f)).
    { exact (exact_extent _ _ (checker_slices_at _ _ (proj1 Good))). }
    assert (Reverse : EqualFile f (withHeader f)).
    { split; [exact Length|]. intros p _. symmetry. exact (existing f p Header). }
    destruct (move_image _ _ Reverse Good Phase) as [Img PhaseOK].
    destruct (linked_exact _ Img PhaseOK) as [Size Same].
    split; [exact (eq_trans Size (eq_sym Length))|].
    intros p _. exact (eq_trans (Same p) (existing f p Header)).
Qed.

Theorem original_by_identity f (value : Z -> word) input rs d target :
  Z.of_nat (List.length input) <= 64110976827376 ->
  value 2642560 <> value 2642472 ->
  EqualFile (assemble f) f ->
  extent (linked (octet f)) = extent f /\
  (forall p, octet (linked (octet f)) p = octet f p) /\
  Observed f value input (W 0) rs d target (model value).
Proof.
  intros Space Distinct Same.
  destruct (proj1 (reconstructs f) Same) as [Good [Phase Header]].
  exact (original_default f value input rs d target Space Distinct Good Phase Header).
Qed.

End X64ReaderLoadedIdentity.
Print Assumptions ConLeche.X64ReaderLoadedIdentity.X64ReaderLoadedIdentity.move_at
  ConLeche.X64ReaderLoadedIdentity.X64ReaderLoadedIdentity.move_checker
  ConLeche.X64ReaderLoadedIdentity.X64ReaderLoadedIdentity.move_image
  ConLeche.X64ReaderLoadedIdentity.X64ReaderLoadedIdentity.reconstructs
  ConLeche.X64ReaderLoadedIdentity.X64ReaderLoadedIdentity.original_by_identity.
